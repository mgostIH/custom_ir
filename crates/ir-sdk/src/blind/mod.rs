//! Blind stripped-binary equivalence evaluation driver, 10-arm manifest, and Arms `A..C`.

pub mod arms_abc;
pub mod driver;
pub mod engine_hook;
pub mod manifest;
pub mod spec;

pub use arms_abc::{
    AdmittedPair, AdmittedSide, AlgebraSummary, BOUNDED_COMPLETE_MAX_LEN, RawAdmittedPair,
    StageInput, TransitionSummary, admit_and_lift, admit_pair, analyze_pair_transitions,
    default_seeds, lift_pair, run_arm_a_core, run_arm_b_core, run_arm_c_probes, select_placement,
};
pub use driver::{
    BlindEngineHook, BlindHookContext, BlindHookOutcome, BlindHookResult, run_blind_equiv,
    run_blind_equiv_with_hook, run_blind_equiv_with_hook_and_checker,
    run_blind_equiv_with_protected,
};
pub use engine_hook::AdvancedEngineHook;
pub use manifest::{ARM_MANIFESTS, ArmManifest, PAIRED_EDGES, SharingMode, arm_manifest};
pub use spec::{
    BlindArm, BlindCliArgs, BlindMetrics, BlindMilestone, BlindOutcome, BlindSpecError,
    BlindSubject, BlindSubmission, BlindTaskSpec, BlindTrack, BlindWitness, CERTIFICATE_FILENAME,
    IncompleteReason, PUBLIC_TASK_SCHEMA, PublishedCertificate, SUBMISSION_SCHEMA, SUPPORTED_ABI,
    TheoremScope, copy_certificate_checked, publish_certificate_atomic_for_inputs,
    write_certificate_atomic, write_certificate_atomic_for_inputs, write_output_atomic_for_inputs,
};

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::{hex_bytes, sha256};
    use ir_core::text::parse;
    use ir_sat::compare::{DisjointIoDomain, IoDifferential};
    use std::{fs, path::Path, time::Instant};

    const RETURN_STUB: &str = "
        %sp:bv64 = read_reg[4,bv64]
        %pc:bv64 = read_mem[bv64, le, align=1] %sp
        %next:bv64 = add %sp, 8:bv64
        write_reg[4,bv64] %next
        indirect_jump 0:bv32, %pc";

    fn synth_io_fn(body: &str) -> ir_core::ast::Function {
        parse(&format!(
            "fn @synth() -> () {{ entry:
                %in:bv64 = read_reg[7,bv64]
                %len:bv64 = read_reg[6,bv64]
                %out:bv64 = read_reg[2,bv64]
                {body}
                {RETURN_STUB}
            }}"
        ))
        .expect("valid synthetic IR")
    }

    fn synth_spec(min_len: u64, max_len: Option<u64>) -> BlindTaskSpec {
        let sha_a = hex_bytes(&sha256::digest(b"left"));
        let sha_b = hex_bytes(&sha256::digest(b"right"));
        BlindTaskSpec {
            task_id: format!("task-{}", "1".repeat(16)),
            contract_version: spec::DEFAULT_CONTRACT_VERSION.to_owned(),
            track: BlindTrack::SuppliedEntry,
            subjects: [
                BlindSubject {
                    role: "ref".to_owned(),
                    path: Path::new("ref.bin").to_path_buf(),
                    image_filename: "ref.bin".to_owned(),
                    image_sha256: sha_a,
                    entry_pc: Some(0x1000),
                    abi: SUPPORTED_ABI.to_owned(),
                    instruction_policy: spec::DEFAULT_INSTRUCTION_POLICY.to_owned(),
                    memory_model: spec::DEFAULT_MEMORY_MODEL.to_owned(),
                    address_guard_policy: spec::DEFAULT_ADDRESS_GUARD_POLICY.to_owned(),
                },
                BlindSubject {
                    role: "cand".to_owned(),
                    path: Path::new("cand.bin").to_path_buf(),
                    image_filename: "cand.bin".to_owned(),
                    image_sha256: sha_b,
                    entry_pc: Some(0x1000),
                    abi: SUPPORTED_ABI.to_owned(),
                    instruction_policy: spec::DEFAULT_INSTRUCTION_POLICY.to_owned(),
                    memory_model: spec::DEFAULT_MEMORY_MODEL.to_owned(),
                    address_guard_policy: spec::DEFAULT_ADDRESS_GUARD_POLICY.to_owned(),
                },
            ],
            target_arch: spec::DEFAULT_TARGET_ARCH.to_owned(),
            min_len,
            max_len,
            abi: SUPPORTED_ABI.to_owned(),
            observation_name: spec::DEFAULT_OBSERVATION_NAME.to_owned(),
            observation_digest: hex_bytes(&sha256::digest(spec::DEFAULT_OBSERVATION_NAME.as_bytes())),
            spec_name: spec::DEFAULT_SPEC_NAME.to_owned(),
            spec_digest: hex_bytes(&sha256::digest(spec::DEFAULT_SPEC_NAME.as_bytes())),
            requires_total: true,
            environment_policy: spec::DEFAULT_ENV_POLICY.to_owned(),
            address_guard_policy: spec::DEFAULT_ADDRESS_GUARD_POLICY.to_owned(),
            lifting_policy: spec::DEFAULT_LIFTING_POLICY.to_owned(),
            supported_fragment: spec::DEFAULT_SUPPORTED_FRAGMENT.to_owned(),
            max_wall_s: 15.0,
            max_work_units: 5_000,
            cache_dir: None,
        }
    }

    #[test]
    fn arm_a_finds_replayed_difference_and_proves_bounded_domain() {
        let domain = DisjointIoDomain::new(1, Some(4)).expect("bounded domain");
        let placement = select_placement(domain, [&[], &[]]).expect("placement");
        let left = synth_io_fn(
            "%b:bv8 = read_mem[bv8, le, align=1] %in
             %z:bv64 = zext[bv64] %b
             write_reg[0,bv64] %z",
        );
        let right = synth_io_fn(
            "%b:bv8 = read_mem[bv8, le, align=1] %in
             %m:bv8 = xor %b, 1:bv8
             %z:bv64 = zext[bv64] %m
             write_reg[0,bv64] %z",
        );
        let spec = synth_spec(1, Some(4));
        let deadline = Instant::now() + std::time::Duration::from_secs(10);

        // Sanity-check direct IoDifferential replay.
        let img = ir_passes::ReadOnlyImage::new(&[]).expect("empty ro");
        let contract = ir_sat::compare::Contract {
            disjoint_io: Some(domain),
            sides: [
                ir_sat::compare::Side {
                    table: None,
                    image: (&img).into(),
                },
                ir_sat::compare::Side {
                    table: None,
                    image: (&img).into(),
                },
            ],
            ..Default::default()
        };
        let diff = IoDifferential::new([&left, &right], &contract, placement).expect("diff");
        assert!(diff.replay(&[0x42], 10_000).expect("replay").refutes());

        // Arm A detects the concrete discrepancy and emits a valid hex witness.
        let diff_input = StageInput {
            spec: &spec,
            functions: [&left, &right],
            domain,
            ranges: [&[], &[]],
            placement,
        };
        let (outcome, stats) = run_arm_a_core(&diff_input, deadline, 200);
        assert!(stats.work_units > 0);
        match outcome {
            arms_abc::StageOutcome::ReplayedDifference { witness, .. } => {
                assert!(spec::validate_witness_against_spec(&spec, &witness).is_ok());
            }
            other @ arms_abc::StageOutcome::LiveTheorem { .. }
            | other @ arms_abc::StageOutcome::Incomplete { .. } => {
                panic!(
                    "expected ReplayedDifference, got {:?}",
                    arms_abc::stage_to_fields(other)
                )
            }
        }

        // Identical functions over bounded [1, 4] produce LiveTheoremOnly (never PortableTheorem).
        let eq_input = StageInput {
            spec: &spec,
            functions: [&left, &left],
            domain,
            ranges: [&[], &[]],
            placement,
        };
        let (eq_outcome, eq_stats) = run_arm_a_core(&eq_input, deadline, 15_000_000);
        assert!(eq_stats.work_units > 0);
        assert!(
            matches!(
                eq_outcome,
                arms_abc::StageOutcome::LiveTheorem {
                    theorem_scope: TheoremScope::PortableMachine,
                    ..
                }
            ),
            "got {:?} with stats={eq_stats:?}",
            arms_abc::stage_to_fields(eq_outcome)
        );

        // Unbounded identical pair must NOT narrow domain: returns Incomplete.
        let unb_domain = DisjointIoDomain::new(1, None).expect("unbounded");
        let unb_spec = synth_spec(1, None);
        let unb_placement = select_placement(unb_domain, [&[], &[]]).expect("placement");
        let unb_input = StageInput {
            spec: &unb_spec,
            functions: [&left, &left],
            domain: unb_domain,
            ranges: [&[], &[]],
            placement: unb_placement,
        };
        let (unb_outcome, _) = run_arm_a_core(&unb_input, deadline, 200);
        assert!(matches!(
            unb_outcome,
            arms_abc::StageOutcome::Incomplete {
                reason: IncompleteReason::NoApplicableTheory,
                ..
            }
        ));
    }

    #[test]
    fn arm_c_generic_probes_are_law_sound_and_task_blind() {
        let domain = DisjointIoDomain::new(1, Some(4)).expect("domain");
        let placement = select_placement(domain, [&[], &[]]).expect("placement");
        let spec = synth_spec(1, Some(4));
        let lin_a = synth_io_fn(
            "%b:bv8 = read_mem[bv8, le, align=1] %in
             %z:bv64 = zext[bv64] %b
             write_reg[0,bv64] %z",
        );
        let input = StageInput {
            spec: &spec,
            functions: [&lin_a, &lin_a],
            domain,
            ranges: [&[], &[]],
            placement,
        };
        let deadline = Instant::now() + std::time::Duration::from_secs(10);
        let (summary, witness, stats, timed_out) = run_arm_c_probes(&input, deadline, 400);
        assert!(!timed_out);
        assert!(witness.is_none());
        assert!(stats.membership_queries > 0);
        assert_eq!(summary.gf2_linear_left, Some(true));
        assert_eq!(summary.gf2_linear_right, Some(true));
        assert_eq!(summary.modular_linear_left, Some(true));
        assert_eq!(summary.modular_linear_right, Some(true));
        assert_eq!(summary.affine_fit_matched, Some(true));

        // Trapping/failed Arm C probes must never fabricate affine_fit_matched: Some(true).
        let trap_fn = parse(
            "fn @trap_synth() -> () { entry:
                %in:bv64 = read_reg[7,bv64]
                %len:bv64 = read_reg[6,bv64]
                %out:bv64 = read_reg[2,bv64]
                trap_exit[unimplemented]
            }",
        )
        .expect("valid trap IR");
        let trap_input = StageInput {
            spec: &spec,
            functions: [&trap_fn, &trap_fn],
            domain,
            ranges: [&[], &[]],
            placement,
        };
        let (trap_summary, trap_wit, trap_stats, _) = run_arm_c_probes(&trap_input, deadline, 30);
        assert!(trap_wit.is_none());
        assert_eq!(trap_summary.affine_fit_matched, None);
        assert!(trap_stats.inconclusive_replays > 0);
        assert!(trap_stats.membership_queries >= 3);

        // Tight budget check verifying stats.work_units <= remaining_work and no bogus affine fit.
        let (short_summary, _, short_stats, short_budget_hit) =
            run_arm_c_probes(&input, deadline, 12);
        assert!(short_budget_hit);
        assert!(short_stats.work_units <= 12);
        assert_eq!(short_summary.affine_fit_matched, None);

        // Non-vacuous Arm C run completing both GF(2) and Modular structured probes
        // and basis fitting on an affine XOR-shifted byte function.
        let shift_fn = synth_io_fn(
            "%b:bv8 = read_mem[bv8, le, align=1] %in
             %s:bv8 = xor %b, 0x55:bv8
             %z:bv64 = zext[bv64] %s
             write_reg[0,bv64] %z",
        );
        let shift_input = StageInput {
            spec: &spec,
            functions: [&shift_fn, &shift_fn],
            domain,
            ranges: [&[], &[]],
            placement,
        };
        let (mid_summary, _, _, mid_budget_hit) = run_arm_c_probes(&shift_input, deadline, 1_200);
        assert!(!mid_budget_hit);
        assert!(mid_summary.probes_run >= 36);
        assert_eq!(mid_summary.gf2_linear_left, Some(true));
        assert_eq!(mid_summary.modular_linear_left, Some(false));
        assert_eq!(mid_summary.affine_fit_matched, Some(true));
    }

    #[test]
    fn budget_exhaustion_cache_dir_and_hook_scope_are_enforced() {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!(
            "ir-sdk-blind-guards-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("temp dir");
        // Same looping stripped ELF64.
        let code = [
            0x31, 0xc0, 0x48, 0x85, 0xf6, 0x74, 0x0a, 0x32, 0x07, 0x48, 0xff, 0xc7, 0x48, 0xff,
            0xce, 0xeb, 0xf1, 0xc3,
        ];
        let (elf, entry) = minimal_stripped_elf64(&code);
        let ref_path = dir.join("ref.elf");
        let cand_path = dir.join("cand.elf");
        fs::write(&ref_path, &elf).expect("write ref");
        fs::write(&cand_path, &elf).expect("write cand");

        // 1. remaining_work exhausted stops before Arm B/C/hook.
        struct PanicIfCalledHook(std::sync::Arc<std::sync::atomic::AtomicBool>);
        impl BlindEngineHook for PanicIfCalledHook {
            fn run(&mut self, _: &BlindHookContext<'_>) -> BlindHookResult {
                self.0.store(true, std::sync::atomic::Ordering::SeqCst);
                panic!("hook must not be called when work budget is exhausted");
            }
        }
        let tight_spec = BlindTaskSpec::from_cli(BlindCliArgs {
            ref_path: ref_path.clone(),
            ref_entry: Some(entry),
            cand_path: cand_path.clone(),
            cand_entry: Some(entry),
            min_len: 0,
            max_len: None,
            abi: SUPPORTED_ABI.to_owned(),
            max_wall_s: 15.0,
            max_work_units: 1,
            cache_dir: Some(dir.join("cache_tight")),
        })
        .expect("tight spec");
        let called = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let mut guard_hook = PanicIfCalledHook(std::sync::Arc::clone(&called));
        let sub_tight = run_blind_equiv_with_hook(&tight_spec, BlindArm::D, Some(&mut guard_hook));
        assert!(!called.load(std::sync::atomic::Ordering::SeqCst));
        assert_eq!(sub_tight.claimed_outcome, BlindOutcome::Incomplete);
        assert_eq!(
            sub_tight.incomplete_reason,
            Some(IncompleteReason::SolverBudget)
        );
        assert_eq!(sub_tight.first_failed_milestone.as_deref(), Some("recover"));

        // Zero budget passed directly to Arm A / Arm B does not clamp upward.
        let domain = DisjointIoDomain::new(0, Some(4)).expect("domain");
        let placement = select_placement(domain, [&[], &[]]).expect("placement");
        let noop_fn = synth_io_fn("");
        let stage_in = StageInput {
            spec: &tight_spec,
            functions: [&noop_fn, &noop_fn],
            domain,
            ranges: [&[], &[]],
            placement,
        };
        let deadline = Instant::now() + std::time::Duration::from_secs(5);
        let (zero_a, zero_stats) = run_arm_a_core(&stage_in, deadline, 0);
        assert_eq!(zero_stats.work_units, 0);
        assert!(matches!(
            zero_a,
            arms_abc::StageOutcome::Incomplete {
                reason: IncompleteReason::SolverBudget,
                ..
            }
        ));
        let trans = analyze_pair_transitions([&noop_fn, &noop_fn]).expect("trans");
        let (zero_b, zero_b_stats) = run_arm_b_core(&stage_in, &trans, None, deadline, 0);
        assert_eq!(zero_b_stats.work_units, 0);
        assert!(matches!(
            zero_b,
            arms_abc::StageOutcome::Incomplete {
                reason: IncompleteReason::SolverBudget,
                ..
            }
        ));

        // 2. cache_dir == None refuses emitting LiveTheoremOnly or PortableTheorem.
        let no_cache_spec = BlindTaskSpec::from_cli(BlindCliArgs {
            ref_path: ref_path.clone(),
            ref_entry: Some(entry),
            cand_path: cand_path.clone(),
            cand_entry: Some(entry),
            min_len: 0,
            max_len: None,
            abi: SUPPORTED_ABI.to_owned(),
            max_wall_s: 15.0,
            max_work_units: 2_000,
            cache_dir: None,
        })
        .expect("no cache spec");
        struct PositiveHook(TheoremScope, bool);
        impl BlindEngineHook for PositiveHook {
            fn run(&mut self, _: &BlindHookContext<'_>) -> BlindHookResult {
                let outcome = if self.1 {
                    BlindHookOutcome::PortableTheorem {
                        theorem_scope: self.0,
                        certificate_bytes: b"cert".to_vec(),
                        notes: "portable".to_owned(),
                    }
                } else {
                    BlindHookOutcome::LiveTheoremOnly {
                        theorem_scope: self.0,
                        evidence_bytes: b"live".to_vec(),
                        notes: "live".to_owned(),
                    }
                };
                BlindHookResult {
                    outcome,
                    extra_milestones: Vec::new(),
                    extra_membership_queries: 0,
                    extra_sat_gates: 0,
                    extra_cdcl_ticks: 0,
                    extra_checker_work: 0,
                    extra_inconclusive_replays: 0,
                    extra_unsupported_replays: 0,
                    extra_budget_exhausted_replays: 0,
                    extra_out_of_domain_models: 0,
                }
            }
        }
        for portable in [false, true] {
            let mut h = PositiveHook(TheoremScope::PortableMachine, portable);
            let sub = run_blind_equiv_with_hook(&no_cache_spec, BlindArm::D, Some(&mut h));
            assert_eq!(sub.claimed_outcome, BlindOutcome::Incomplete);
            assert_eq!(
                sub.incomplete_reason,
                Some(IncompleteReason::CertificateBudget)
            );
            assert_eq!(
                sub.first_failed_milestone.as_deref(),
                Some("missing_cache_dir")
            );
        }

        // 3. Hook returning disallowed theorem_scope under is_total == true is rejected.
        let cached_spec = BlindTaskSpec::from_cli(BlindCliArgs {
            ref_path,
            ref_entry: Some(entry),
            cand_path,
            cand_entry: Some(entry),
            min_len: 0,
            max_len: None,
            abi: SUPPORTED_ABI.to_owned(),
            max_wall_s: 15.0,
            max_work_units: 2_000,
            cache_dir: Some(dir.join("cache_ok")),
        })
        .expect("cached spec");
        for bad_scope in [
            TheoremScope::PartialCorrectness,
            TheoremScope::Conditional,
            TheoremScope::CheckedArithLemma,
            TheoremScope::RefutedVc,
        ] {
            for portable in [false, true] {
                let mut h = PositiveHook(bad_scope, portable);
                let sub = run_blind_equiv_with_hook(&cached_spec, BlindArm::D, Some(&mut h));
                assert_eq!(sub.claimed_outcome, BlindOutcome::Incomplete);
                assert_eq!(
                    sub.incomplete_reason,
                    Some(IncompleteReason::CheckerUnsupported)
                );
                assert_eq!(sub.first_failed_milestone.as_deref(), Some("verify"));
            }
        }

        // 3b. Unverified hook claiming PortableTheorem without standalone checker is refused.
        {
            let mut h = PositiveHook(TheoremScope::PortableMachine, true);
            let sub = run_blind_equiv_with_hook(&cached_spec, BlindArm::D, Some(&mut h));
            assert_eq!(sub.claimed_outcome, BlindOutcome::Incomplete);
            assert_eq!(
                sub.incomplete_reason,
                Some(IncompleteReason::CheckerUnsupported)
            );
            assert_eq!(sub.first_failed_milestone.as_deref(), Some("verify"));
            assert!(!dir.join("cache_ok").join(CERTIFICATE_FILENAME).exists());
        }

        // 4. Hook over-budget work units (and overflow) must be rejected before accepting/persisting.
        struct OverBudgetHook(u64);
        impl BlindEngineHook for OverBudgetHook {
            fn run(&mut self, _: &BlindHookContext<'_>) -> BlindHookResult {
                BlindHookResult {
                    outcome: BlindHookOutcome::PortableTheorem {
                        theorem_scope: TheoremScope::PortableMachine,
                        certificate_bytes: b"should-not-write".to_vec(),
                        notes: "over budget".to_owned(),
                    },
                    extra_milestones: vec![
                        BlindMilestone {
                            name: "m1".to_owned(),
                            wall_seconds: 0.0,
                            work_units: self.0,
                        },
                        BlindMilestone {
                            name: "m2".to_owned(),
                            wall_seconds: 0.0,
                            work_units: 10,
                        },
                    ],
                    extra_membership_queries: 0,
                    extra_sat_gates: 0,
                    extra_cdcl_ticks: 0,
                    extra_checker_work: 0,
                    extra_inconclusive_replays: 0,
                    extra_unsupported_replays: 0,
                    extra_budget_exhausted_replays: 0,
                    extra_out_of_domain_models: 0,
                }
            }
        }
        let over_cache = dir.join("cache_over");
        let over_spec = BlindTaskSpec::from_cli(BlindCliArgs {
            ref_path: cached_spec.subjects[0].path.clone(),
            ref_entry: Some(entry),
            cand_path: cached_spec.subjects[1].path.clone(),
            cand_entry: Some(entry),
            min_len: 0,
            max_len: None,
            abi: SUPPORTED_ABI.to_owned(),
            max_wall_s: 15.0,
            max_work_units: 2_000,
            cache_dir: Some(over_cache.clone()),
        })
        .expect("over spec");
        for work in [5_000, u64::MAX] {
            let mut h = OverBudgetHook(work);
            let sub = run_blind_equiv_with_hook(&over_spec, BlindArm::D, Some(&mut h));
            assert_eq!(sub.claimed_outcome, BlindOutcome::Incomplete);
            assert_eq!(sub.incomplete_reason, Some(IncompleteReason::SolverBudget));
            assert_eq!(sub.first_failed_milestone.as_deref(), Some("verify"));
            assert!(!over_cache.join(CERTIFICATE_FILENAME).exists());
        }

        // 5. Non-diverging hook witness must fail independent multi-fill replay.
        struct BogusWitnessHook;
        impl BlindEngineHook for BogusWitnessHook {
            fn run(&mut self, ctx: &BlindHookContext<'_>) -> BlindHookResult {
                BlindHookResult {
                    outcome: BlindHookOutcome::ReplayedDifference {
                        witness: BlindWitness {
                            input_bytes_hex: "0102".to_owned(),
                            environment_choices: vec![(
                                "environment_policy".to_owned(),
                                ctx.spec.environment_policy.clone(),
                            )],
                            expected_disagreement: "fake".to_owned(),
                        },
                        notes: "bogus".to_owned(),
                    },
                    extra_milestones: Vec::new(),
                    extra_membership_queries: 0,
                    extra_sat_gates: 0,
                    extra_cdcl_ticks: 0,
                    extra_checker_work: 0,
                    extra_inconclusive_replays: 0,
                    extra_unsupported_replays: 0,
                    extra_budget_exhausted_replays: 0,
                    extra_out_of_domain_models: 0,
                }
            }
        }
        let mut bogus = BogusWitnessHook;
        let sub_bogus = run_blind_equiv_with_hook(&cached_spec, BlindArm::D, Some(&mut bogus));
        assert_eq!(sub_bogus.claimed_outcome, BlindOutcome::Incomplete);
        assert_eq!(
            sub_bogus.incomplete_reason,
            Some(IncompleteReason::ReplayInconclusive)
        );
        assert_eq!(sub_bogus.first_failed_milestone.as_deref(), Some("replay"));

        // 6. ram_limits_for_budget stays 1:1 with remaining_work (no 200x inflation),
        // and Arm A bounds worst-case cases + branch_runs + branch_proposals <= remaining_work.
        let lim = arms_abc::ram_limits_for_budget(17);
        assert!(lim.max_gates <= 17);
        assert!(lim.max_ticks <= 17);
        for rem in [0u64, 1, 4, 7, 8, 12, 200, 2_000, u64::MAX] {
            let (cases, runs) = arms_abc::arm_a_search_bounds(rem);
            let worst = (cases as u64)
                .checked_mul((runs as u64).checked_add(1).expect("no overflow"))
                .expect("no overflow");
            assert!(worst <= rem, "rem={rem} cases={cases} runs={runs} worst={worst}");
        }
        assert_eq!(arms_abc::arm_a_search_bounds(0), (0, 0));

        // 6b. Zero-work hook with non-zero inconclusive replay counter must be rejected.
        struct ZeroWorkHook;
        impl BlindEngineHook for ZeroWorkHook {
            fn run(&mut self, _: &BlindHookContext<'_>) -> BlindHookResult {
                BlindHookResult {
                    outcome: BlindHookOutcome::Incomplete {
                        reason: IncompleteReason::NoApplicableTheory,
                        first_failed_milestone: "fit".to_owned(),
                        notes: "sneaky".to_owned(),
                    },
                    extra_milestones: vec![BlindMilestone {
                        name: "zero".to_owned(),
                        wall_seconds: 0.0,
                        work_units: 0,
                    }],
                    extra_membership_queries: 0,
                    extra_sat_gates: 0,
                    extra_cdcl_ticks: 0,
                    extra_checker_work: 0,
                    extra_inconclusive_replays: 1,
                    extra_unsupported_replays: 0,
                    extra_budget_exhausted_replays: 0,
                    extra_out_of_domain_models: 0,
                }
            }
        }
        let mut zero_hook = ZeroWorkHook;
        let sub_zero = run_blind_equiv_with_hook(&cached_spec, BlindArm::D, Some(&mut zero_hook));
        assert_eq!(sub_zero.claimed_outcome, BlindOutcome::Incomplete);
        assert_eq!(sub_zero.incomplete_reason, Some(IncompleteReason::SolverBudget));
        assert_eq!(sub_zero.first_failed_milestone.as_deref(), Some("verify"));

        // 7. Oversized hook witness hex (>= 131_072) is rejected as ReplayBudget before decoding.
        struct HugeWitnessHook;
        impl BlindEngineHook for HugeWitnessHook {
            fn run(&mut self, ctx: &BlindHookContext<'_>) -> BlindHookResult {
                BlindHookResult {
                    outcome: BlindHookOutcome::ReplayedDifference {
                        witness: BlindWitness {
                            input_bytes_hex: "00".repeat(65_536),
                            environment_choices: vec![(
                                "environment_policy".to_owned(),
                                ctx.spec.environment_policy.clone(),
                            )],
                            expected_disagreement: "huge".to_owned(),
                        },
                        notes: "huge".to_owned(),
                    },
                    extra_milestones: Vec::new(),
                    extra_membership_queries: 0,
                    extra_sat_gates: 0,
                    extra_cdcl_ticks: 0,
                    extra_checker_work: 0,
                    extra_inconclusive_replays: 0,
                    extra_unsupported_replays: 0,
                    extra_budget_exhausted_replays: 0,
                    extra_out_of_domain_models: 0,
                }
            }
        }
        let mut huge = HugeWitnessHook;
        let sub_huge = run_blind_equiv_with_hook(&cached_spec, BlindArm::D, Some(&mut huge));
        assert_eq!(sub_huge.claimed_outcome, BlindOutcome::Incomplete);
        assert_eq!(sub_huge.incomplete_reason, Some(IncompleteReason::ReplayBudget));
        assert_eq!(sub_huge.first_failed_milestone.as_deref(), Some("replay"));
        assert!(!sub_huge.milestones.iter().any(|m| m.name == "replay"));
        assert_eq!(sub_huge.metrics.out_of_domain_models, 0);
        assert!(sub_huge.metrics.budget_exhausted_replays > 0);

        // 8. lift_pair rejects a spec whose binding disagrees with raw_pair.
        let (raw_pair, _) = admit_pair(&cached_spec).expect("admit raw pair");
        let mut altered_spec = cached_spec.clone();
        altered_spec.task_id = format!("task-{}", "9".repeat(16));
        assert!(lift_pair(&altered_spec, raw_pair).is_err());

        // 9. Direct unit check of the replay helper (`verify_replay_witness_detailed`)
        // on a diverging stripped ELF64 pair (Arm A itself catches 1-byte differences
        // before Arm D's hook executes).
        // ref: movzx eax, byte [rdi]; ret   (0f b6 07 c3)
        // cand: movzx eax, byte [rdi]; xor eax, 1; ret (0f b6 07 83 f0 01 c3)
        let (div_ref_elf, div_entry) = minimal_stripped_elf64(&[0x0f, 0xb6, 0x07, 0xc3]);
        let (div_cand_elf, _) = minimal_stripped_elf64(&[0x0f, 0xb6, 0x07, 0x83, 0xf0, 0x01, 0xc3]);
        let div_ref_path = dir.join("div_ref.elf");
        let div_cand_path = dir.join("div_cand.elf");
        fs::write(&div_ref_path, &div_ref_elf).expect("write div_ref");
        fs::write(&div_cand_path, &div_cand_elf).expect("write div_cand");
        let div_spec = BlindTaskSpec::from_cli(BlindCliArgs {
            ref_path: div_ref_path,
            ref_entry: Some(div_entry),
            cand_path: div_cand_path,
            cand_entry: Some(div_entry),
            min_len: 1,
            max_len: None,
            abi: SUPPORTED_ABI.to_owned(),
            max_wall_s: 15.0,
            max_work_units: 2_000,
            cache_dir: Some(dir.join("cache_div")),
        })
        .expect("div spec");
        let (div_admitted, _, _) = admit_and_lift(&div_spec).expect("lift div pair");
        let div_stage = StageInput {
            spec: &div_spec,
            functions: [
                div_admitted.sides[0].program.original().function(),
                div_admitted.sides[1].program.original().function(),
            ],
            domain: div_admitted.domain,
            ranges: [
                div_admitted.sides[0].readonly_ranges.as_slice(),
                div_admitted.sides[1].readonly_ranges.as_slice(),
            ],
            placement: div_admitted.placement,
        };
        let mut rstats = arms_abc::StageStats::default();
        match arms_abc::verify_replay_witness_detailed(&div_stage, &[0x42], 10_000, &mut rstats) {
            arms_abc::ReplayCheck::Refuted(w) => {
                assert_eq!(w.input_bytes_hex, "42");
                assert!(w.expected_disagreement.contains("0x42!=0x43"));
                assert_eq!(w.environment_choices.len(), 3);
            }
            arms_abc::ReplayCheck::BudgetExhausted | arms_abc::ReplayCheck::Inconclusive => {
                panic!("expected refuted witness on diverging pair");
            }
        }
        // Fuel-exhausted replay on multi-instruction ELF must classify as BudgetExhausted
        // without double-counting into inconclusive_replays.
        let mut fuel_stats = arms_abc::StageStats::default();
        let fuel_res =
            arms_abc::verify_replay_witness_detailed(&div_stage, &[0x42], 1, &mut fuel_stats);
        assert!(matches!(fuel_res, arms_abc::ReplayCheck::BudgetExhausted));
        assert_eq!(fuel_stats.budget_exhausted_replays, 3);
        assert_eq!(fuel_stats.inconclusive_replays, 0);
        assert_eq!(fuel_stats.membership_queries, 3);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn blind_module_contains_no_task_family_tokens_or_unsafe_or_home_paths() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/blind");
        // Encode restricted fragments shifted by +1 byte so no literal token or
        // palindrome appears in this source file.
        let banned_shifted: [&[u8]; 12] = [
            b"dsd43d",
            b"dsd",
            b"vug9",
            b"smf",
            b"nfnnpef",
            b"0ipnf0efoojt",
            b"bmmpx)votbgf`dpef*",
            b"93g74c89",
            b"fec99431",
            b"22fd7g75",
            b"15d22ec8",
            b"2216",
        ];
        let mut checked = 0usize;
        for entry in fs::read_dir(&dir).expect("read blind dir") {
            let entry = entry.expect("dir entry");
            let path = entry.path();
            if path.extension().and_then(|s| s.to_str()) != Some("rs") {
                continue;
            }
            let raw_lower = fs::read_to_string(&path)
                .expect("read rs")
                .to_ascii_lowercase();
            let squashed = raw_lower.replace('_', "");
            for encoded in banned_shifted {
                let needle: String = encoded.iter().map(|b| (b - 1) as char).collect();
                let hit = raw_lower.contains(&needle)
                    || (needle.len() >= 4 && squashed.contains(&needle));
                assert!(
                    !hit,
                    "restricted token found in {}",
                    path.display()
                );
            }
            checked += 1;
        }
        assert!(checked >= 5, "expected at least 5 blind source files");
    }

    fn minimal_stripped_elf64(code: &[u8]) -> (Vec<u8>, u64) {
        let base: u64 = 0x40_0000;
        let header_size = 64usize;
        let phdr_size = 56usize;
        let code_off = 0x1000usize;
        let entry = base + code_off as u64;
        let mut img = vec![0u8; code_off + code.len()];
        // ELF64 little-endian executable for x86-64.
        img[0..4].copy_from_slice(b"\x7fELF");
        img[4] = 2; // ELFCLASS64
        img[5] = 1; // ELFDATA2LSB
        img[6] = 1; // EV_CURRENT
        img[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
        img[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        img[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
        img[24..32].copy_from_slice(&entry.to_le_bytes()); // e_entry
        img[32..40].copy_from_slice(&(header_size as u64).to_le_bytes()); // e_phoff
        img[52..54].copy_from_slice(&(header_size as u16).to_le_bytes()); // e_ehsize
        img[54..56].copy_from_slice(&(phdr_size as u16).to_le_bytes()); // e_phentsize
        img[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
        // PT_LOAD (RX), file offset 0 -> vaddr 0x400000
        let img_len = img.len() as u64;
        let ph = &mut img[header_size..header_size + phdr_size];
        ph[0..4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        ph[4..8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
        ph[8..16].copy_from_slice(&0u64.to_le_bytes()); // p_offset
        ph[16..24].copy_from_slice(&base.to_le_bytes()); // p_vaddr
        ph[24..32].copy_from_slice(&base.to_le_bytes()); // p_paddr
        ph[32..40].copy_from_slice(&img_len.to_le_bytes()); // p_filesz
        ph[40..48].copy_from_slice(&img_len.to_le_bytes()); // p_memsz
        ph[48..56].copy_from_slice(&0x1000u64.to_le_bytes()); // p_align
        img[code_off..code_off + code.len()].copy_from_slice(code);
        (img, entry)
    }

    struct StubHook;
    impl BlindEngineHook for StubHook {
        fn run(&mut self, ctx: &BlindHookContext<'_>) -> BlindHookResult {
            assert_eq!(ctx.arm, BlindArm::D);
            assert!(ctx.manifest.residual_lstar);
            assert!(!ctx.manifest.ice_horn);
            assert!(ctx.transitions.is_some());
            assert!(ctx.algebra.is_some());
            BlindHookResult {
                outcome: BlindHookOutcome::Incomplete {
                    reason: IncompleteReason::InsufficientVocabulary,
                    first_failed_milestone: "fit".to_owned(),
                    notes: "hook ran cleanly".to_owned(),
                },
                extra_milestones: vec![BlindMilestone {
                    name: "refine".to_owned(),
                    wall_seconds: 0.001,
                    work_units: 7,
                }],
                extra_membership_queries: 3,
                extra_sat_gates: 11,
                extra_cdcl_ticks: 5,
                extra_checker_work: 0,
                extra_inconclusive_replays: 0,
                extra_unsupported_replays: 0,
                extra_budget_exhausted_replays: 0,
                extra_out_of_domain_models: 0,
            }
        }
    }

    #[test]
    fn driver_handles_stripped_elf_arm_d_hook_and_track_2_recovery() {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!(
            "ir-sdk-blind-driver-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("temp dir");
        // Loop over rsi bytes accumulating XOR into rax:
        // +0 xor eax,eax; +2 test rsi,rsi; +5 jz +10 (->+17); +7 xor al,[rdi];
        // +9 inc rdi; +12 dec rsi; +15 jmp -15 (->+2); +17 ret
        let code = [
            0x31, 0xc0, 0x48, 0x85, 0xf6, 0x74, 0x0a, 0x32, 0x07, 0x48, 0xff, 0xc7, 0x48, 0xff,
            0xce, 0xeb, 0xf1, 0xc3,
        ];
        let (elf, entry) = minimal_stripped_elf64(&code);
        let ref_path = dir.join("ref.elf");
        let cand_path = dir.join("cand.elf");
        fs::write(&ref_path, &elf).expect("write ref");
        fs::write(&cand_path, &elf).expect("write cand");

        let spec = BlindTaskSpec::from_cli(BlindCliArgs {
            ref_path: ref_path.clone(),
            ref_entry: Some(entry),
            cand_path: cand_path.clone(),
            cand_entry: Some(entry),
            min_len: 0,
            max_len: None,
            abi: SUPPORTED_ABI.to_owned(),
            max_wall_s: 15.0,
            max_work_units: 2_000,
            cache_dir: Some(dir.join("cache")),
        })
        .expect("valid cli spec");

        let sub_d = run_blind_equiv(&spec, BlindArm::D);
        assert_eq!(sub_d.claimed_outcome, BlindOutcome::Incomplete, "{}", sub_d.notes);
        assert_eq!(
            sub_d.first_failed_milestone.as_deref(),
            Some("engine_hook_pending"),
            "notes={}",
            sub_d.notes
        );
        assert_eq!(sub_d.domain_max_len, None);
        assert!(sub_d.metrics.work_units > 0);

        let mut hook = StubHook;
        let sub_hook = run_blind_equiv_with_hook(&spec, BlindArm::D, Some(&mut hook));
        assert_eq!(sub_hook.claimed_outcome, BlindOutcome::Incomplete);
        assert_eq!(
            sub_hook.incomplete_reason,
            Some(IncompleteReason::InsufficientVocabulary)
        );
        assert_eq!(sub_hook.metrics.sat_gates, 11);
        assert_eq!(sub_hook.metrics.cdcl_ticks, 5);
        assert_eq!(sub_hook.notes, "hook ran cleanly");

        // Track 2 omits entry_pc and returns TRANSITION_RECOVERY cleanly.
        let t2 = BlindTaskSpec::from_cli(BlindCliArgs {
            ref_path,
            ref_entry: None,
            cand_path,
            cand_entry: None,
            min_len: 0,
            max_len: None,
            abi: SUPPORTED_ABI.to_owned(),
            max_wall_s: 15.0,
            max_work_units: 2_000,
            cache_dir: None,
        })
        .expect("valid track 2 cli spec");
        let sub_t2 = run_blind_equiv(&t2, BlindArm::A);
        assert_eq!(sub_t2.claimed_outcome, BlindOutcome::Incomplete);
        assert_eq!(
            sub_t2.incomplete_reason,
            Some(IncompleteReason::TransitionRecovery)
        );
        assert!(sub_t2.entry_pcs.is_empty());

        let _ = fs::remove_dir_all(&dir);
    }
}
