
open IRRegisters

private abbrev TestStep := Step Bool Nat Nat Nat
private abbrev TestState := State Bool Nat Nat
private abbrev TestCFG := CFG Nat Bool Nat Nat Nat
private abbrev TestTrace := List (Observation Nat Nat Nat)

namespace MustOverwriteTest

private def base : TestState := ⟨fun r => if r then 7 else 3, 10⟩

private def prepare : TestStep :=
  ⟨.event, [false], fun _ _ => True, fun _ => none,
    fun world inputs => (world + inputs.headD 0, inputs.headD 0)⟩

private def overwrite : TestStep :=
  ⟨.event, [], fun _ _ => True, fun r => if r then some (fun _ _ => 2) else none,
    fun world _ => (world, 0)⟩

private def skipWrite : TestStep := { overwrite with writes := fun _ => none }
private def memory : TestStep := { prepare with kind := .memory, reads := [true] }
private def ret : TestStep := { memory with kind := .exit, effect := fun w xs => (w, xs.headD 0) }

private inductive Edge : Bool → Nat → TestStep → Nat → Prop
  | prepare : Edge allowSkip 0 MustOverwriteTest.prepare 1
  | overwrite : Edge allowSkip 1 MustOverwriteTest.overwrite 2
  | skip : Edge true 1 skipWrite 2
  | memory : Edge allowSkip 2 MustOverwriteTest.memory 3
  | ret : Edge allowSkip 3 MustOverwriteTest.ret 4
  | nonreturning : Edge allowSkip 0 MustOverwriteTest.memory 5

private def graph (allowSkip : Bool) : TestCFG := ⟨Edge allowSkip⟩
private def normal (point : Nat) : Prop := point = 4

private theorem mustOverwrite : (graph false).MustOverwriteOnReturn true 0 normal := by
  intro initial finish last steps obs run returns
  change finish = 4 at returns
  cases run with
  | nil => cases returns
  | cons first _ tail =>
    cases first with
    | prepare =>
      cases tail with
      | nil => cases returns
      | cons next _ _ =>
        cases next
        exact .later (by simp [prepare]) rfl (.here (by simp [overwrite]) rfl)
    | nonreturning =>
      cases tail with
      | nil => cases returns
      | cons next _ _ => cases next

private theorem agree : State.AgreeExcept true (base.write true 99) base := by
  refine ⟨rfl, ?_⟩
  intro q hq
  cases q with
  | false => rfl
  | true => exact (hq rfl).elim

-- A real returning execution has identical memory/exit observations and even
-- identical final registers after changing the pre-call register.
example : (graph false).Run 0 base 4 (ret.run (memory.run (overwrite.run (prepare.run base))))
    [prepare, overwrite, memory, ret]
    [⟨.event, [3], 3, 13⟩, ⟨.event, [], 0, 13⟩, ⟨.memory, [2], 2, 15⟩,
     ⟨.exit, [2], 2, 15⟩] := by
  apply (must_overwrite_liveness_transfer mustOverwrite agree rfl).mp
  have equal : overwrite.run (prepare.run (base.write true 99)) =
      overwrite.run (prepare.run base) := by
    apply State.ext
    · funext r
      cases r <;> rfl
    · rfl
  rw [← equal]
  exact .cons Edge.prepare trivial (.cons Edge.overwrite trivial
    (.cons Edge.memory trivial (.cons Edge.ret trivial .nil)))

private theorem returnsViaSkip (s : TestState) :
    let a := prepare.run s
    let b := skipWrite.run a
    let c := memory.run b
    (graph true).Run 0 s 4 (ret.run c) [prepare, skipWrite, memory, ret]
      [prepare.observe s, skipWrite.observe a, memory.observe b, ret.observe c] := by
  exact .cons Edge.prepare trivial (.cons Edge.skip trivial
    (.cons Edge.memory trivial (.cons Edge.ret trivial .nil)))

-- A may-write is not a must-write: the graph still has the overwrite path,
-- but the bypassing normal return keeps the old value and changes memory.
example : ¬ (graph true).MustOverwriteOnReturn true 0 normal := by
  intro must
  have first := must (returnsViaSkip base) rfl
  cases first with
  | here _ hw => cases hw
  | later _ _ rest =>
    cases rest with
    | here _ hw => cases hw
    | later _ _ rest =>
      cases rest with
      | here hr _ | later hr _ _ => exact hr (by simp [memory, prepare])

private def skipped (s : TestState) : TestState := ret.run (memory.run (skipWrite.run (prepare.run s)))

private def eventsAlong (s : TestState) : List TestStep → List Nat
  | [] => []
  | step :: steps => (step.observe s).event :: eventsAlong (step.run s) steps

private theorem runEvents {cfg : TestCFG} (run : cfg.Run p s finish last steps obs) :
    obs.map Observation.event = eventsAlong s steps := by
  induction run with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg (List.cons _) ih

-- Changing the old value changes memory and loses the actual trace, even
-- allowing any final state from the other run over the same sequence of steps.
example : ∃ obs : TestTrace,
    (graph true).Run 0 (base.write true 99) 4 (skipped (base.write true 99))
      [prepare, skipWrite, memory, ret] obs ∧
    (skipped (base.write true 99)).world ≠ (skipped base).world ∧
    ¬ (∃ last, (graph true).Run 0 base 4 last [prepare, skipWrite, memory, ret] obs) := by
  have original := returnsViaSkip (base.write true 99)
  refine ⟨_, original, by decide, ?_⟩
  rintro ⟨_, matched⟩
  have different : eventsAlong base [prepare, skipWrite, memory, ret] ≠
      eventsAlong (base.write true 99) [prepare, skipWrite, memory, ret] := by decide
  exact different ((runEvents matched).symm.trans (runEvents original))

-- The certified graph is not equivalent on *nonreturning* paths: a real
-- memory observation on the other branch sees the pre-call register.
example : ∃ left right : TestTrace,
    (graph false).Run 0 (base.write true 99) 5 (memory.run (base.write true 99)) [memory] left ∧
    (graph false).Run 0 base 5 (memory.run base) [memory] right ∧
    left.map Observation.event ≠ right.map Observation.event := by
  exact ⟨_, _, .cons Edge.nonreturning trivial .nil, .cons Edge.nonreturning trivial .nil, by decide⟩

end MustOverwriteTest

namespace SpecializationTest

private def argState (arg : Nat) : TestState := ⟨fun r => if r then arg else 0, 5⟩

private def branch (arg : Nat) : TestStep :=
  ⟨.transfer, [true], fun _ inputs => inputs = [arg], fun _ => none, fun world _ => (world, 0)⟩

private def store (tag : Nat) : TestStep :=
  ⟨.memory, [], fun _ _ => True, fun _ => none, fun world _ => (world + tag, tag)⟩

private inductive Edge : Nat → TestStep → Nat → Prop
  | hot : Edge 0 (branch 11) 1
  | cold : Edge 0 (branch 12) 2
  | hotStore : Edge 1 (store 17) 3
  | coldStore : Edge 2 (store 31) 3

private def dispatch : TestCFG := ⟨Edge⟩
private def keep (p : Nat) (_ : TestStep) (q : Nat) : Prop := p ≠ 2 ∧ q ≠ 2
private def hotArg (s : TestState) : Prop := s.regs true = 11

private theorem staysHot {p step q s} (hot : hotArg s) (edge : Edge p step q)
    (enabled : step.Enabled s) : q ≠ 2 := by
  cases edge with
  | hot | hotStore | coldStore => decide
  | cold =>
    have inputs : [s.regs true] = [12] := enabled
    have bad : (11 : Nat) = 12 := hot.symm.trans (List.cons.inj inputs).1
    cases bad

private def certificate : dispatch.GuardedPruning keep 0 hotArg where
  invariant p s := p ≠ 2 ∧ hotArg s
  entry_valid h := ⟨by decide, h⟩
  keeps h edge enabled := ⟨h.1, staysHot h.2 edge enabled⟩
  preserves h edge enabled := by
    refine ⟨staysHot h.2 edge enabled, ?_⟩
    cases edge <;> exact h.2

-- A transfer relation saying that every observed memory access has the
-- selected field tag. We prove it on the restricted graph, not the original.
private def tagged (tag : Nat) (_ : TestState) (_ : Nat) (_ : TestState) (obs : TestTrace) : Prop :=
  ∀ o ∈ obs, o.kind = .memory → o.event = tag

private theorem hotSummary : (dispatch.restrict keep).Covers 0 hotArg (tagged 17) := by
  have coversAll {p initial finish last steps obs}
      (run : (dispatch.restrict keep).Run p initial finish last steps obs) :
      tagged 17 initial finish last obs := by
    induction run with
    | nil => intro o h; cases h
    | cons kept _ _ ih =>
      intro o found kind
      rcases List.mem_cons.mp found with eq | rest
      · subst o
        obtain ⟨edge, allowed⟩ := kept
        cases edge with
        | hot | cold => cases kind
        | hotStore => rfl
        | coldStore => exact (allowed.1 rfl).elim
      · exact ih o rest kind
  intro initial finish last steps obs _ run
  exact coversAll run

private def caller (s : TestState) : Prop := s.world = 5 ∧ hotArg s

private theorem hotCaller : dispatch.Covers 0 caller (tagged 17) :=
  constant_argument_specialization certificate hotSummary (fun h => h.2)

-- The selected field is genuinely observed by an original execution from the
-- caller, including its world update. The specialized summary covers it.
example : let initial := argState 11
    let last := (store 17).run ((branch 11).run initial)
    let obs : TestTrace := [⟨.transfer, [11], 0, 5⟩, ⟨.memory, [], 17, 22⟩]
    dispatch.Run 0 initial 3 last [branch 11, store 17] obs ∧
      last.world = 22 ∧ tagged 17 initial 3 last obs := by
  dsimp only
  have run := CFG.Run.cons (cfg := dispatch) Edge.hot (s := argState 11) rfl
    (.cons Edge.hotStore trivial .nil)
  exact ⟨run, rfl, hotCaller ⟨rfl, rfl⟩ run⟩

-- Without the guard the pruned edge really is enabled, and its original run
-- observes a different field. Neither the pruning nor the summary is sound
-- for arbitrary call states.
example : ¬ Nonempty (dispatch.GuardedPruning keep 0 (fun _ => True)) := by
  rintro ⟨cert⟩
  have bad := cert.keeps (cert.entry_valid (s := argState 12) trivial) Edge.cold rfl
  exact bad.2 rfl

example : ¬ dispatch.Covers 0 (fun _ => True) (tagged 17) := by
  intro covers
  have run := CFG.Run.cons (cfg := dispatch) Edge.cold (s := argState 12) rfl
    (.cons Edge.coldStore trivial .nil)
  have bad := covers trivial run ((store 31).observe ((branch 12).run (argState 12)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl
  change (31 : Nat) = 17 at bad
  cases bad

end SpecializationTest
