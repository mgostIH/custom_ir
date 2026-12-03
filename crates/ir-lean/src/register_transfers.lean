import Lean

set_option warningAsError true

namespace IRRegisters

@[ext]
structure State (Reg Value World : Type) where
  regs : Reg → Value
  world : World

def State.write [DecidableEq Reg] (s : State Reg Value World) (r : Reg) (v : Value) :
    State Reg Value World :=
  { s with regs := fun q => if q = r then v else s.regs q }

def State.AgreeExcept (r : Reg) (a b : State Reg Value World) : Prop :=
  a.world = b.world ∧ ∀ q, q ≠ r → a.regs q = b.regs q

def State.project (s : State Reg Value World) (reads : List Reg) : List Value :=
  reads.map s.regs

inductive Kind where
  | read | transfer | call | exit | memory | event

structure Observation (Value World Event : Type) where
  kind : Kind
  inputs : List Value
  event : Event
  world : World

/-- A step first reads its declared registers, then updates its definite
writes. Enablement (including branch targets), the ambient state (e.g.
memory), and events may depend on the old ambient state and these reads only.
Registers not definitely written are preserved by this step. An opaque
observer must declare all registers it can see, or remain outside this model.

`World` contains the ambient state (including memory). `Event` must describe
any observable effect not captured by that state's transition, such as the
address, width, or value of a memory access. An unmodeled dependence or
observer cannot be justified by the theorems below. -/
structure Step (Reg Value World Event : Type) where
  kind : Kind
  reads : List Reg
  enabled : World → List Value → Prop
  writes : Reg → Option (World → List Value → Value)
  effect : World → List Value → World × Event

def Step.Enabled (step : Step Reg Value World Event) (s : State Reg Value World) : Prop :=
  step.enabled s.world (s.project step.reads)

def Step.run (step : Step Reg Value World Event) (s : State Reg Value World) :
    State Reg Value World :=
  let input := s.project step.reads
  { regs := fun r => match step.writes r with
    | none => s.regs r
    | some f => f s.world input
    world := (step.effect s.world input).1 }

def Step.observe (step : Step Reg Value World Event) (s : State Reg Value World) :
    Observation Value World Event :=
  let input := s.project step.reads
  let (world, event) := step.effect s.world input
  ⟨step.kind, input, event, world⟩

structure CFG (Point Reg Value World Event : Type) where
  edge : Point → Step Reg Value World Event → Point → Prop

/-- Finite reachable executions, recording the executed steps and the ordered
observations, including the ambient state after each step. An ABI exit must be
an explicit step whose reads project the exposed registers. Ending a prefix
is not an exit. -/
inductive CFG.Run (cfg : CFG Point Reg Value World Event) :
    Point → State Reg Value World → Point → State Reg Value World →
      List (Step Reg Value World Event) → List (Observation Value World Event) → Prop
  | nil : cfg.Run p s p s [] []
  | cons : cfg.edge p step q → step.Enabled s → cfg.Run q (step.run s) f last steps obs →
      cfg.Run p s f last (step :: steps) (step.observe s :: obs)

/-- Backwards may-liveness. A read counts before writes of the same step;
propagation from a later read stops only at a definite overwrite. Edge
feasibility is ignored here, so unreachability is never needed to kill a read. -/
inductive CFG.Live (cfg : CFG Point Reg Value World Event) (r : Reg) : Point → Prop
  | read : cfg.edge p step q → r ∈ step.reads → cfg.Live r p
  | later : cfg.edge p step q → step.writes r = none → cfg.Live r q → cfg.Live r p

/-- In the actual step order, a definite write occurs with no earlier
observation of `r`, including in the writing step's read phase. -/
inductive OverwritesFirst (r : Reg) : List (Step Reg Value World Event) → Prop
  | here : r ∉ step.reads → step.writes r = some write → OverwritesFirst r (step :: rest)
  | later : r ∉ step.reads → step.writes r = none → OverwritesFirst r rest →
      OverwritesFirst r (step :: rest)

/-- Quantifies over all initial register banks and ambient states, and every
enabled execution returning normally. The caller supplies the normal return
points, reached after explicit exit observations. Paths ending elsewhere,
including fault and nonreturning prefixes, are not certified by this predicate. -/
def CFG.MustOverwriteOnReturn (cfg : CFG Point Reg Value World Event) (r : Reg)
    (entry : Point) (normalReturn : Point → Prop) : Prop :=
  ∀ {initial finish last steps obs}, cfg.Run entry initial finish last steps obs →
    normalReturn finish → OverwritesFirst r steps

private theorem State.AgreeExcept.symm (h : State.AgreeExcept r a b) :
    State.AgreeExcept r b a :=
  ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩

private theorem project_eq {reads : List Reg} (h : State.AgreeExcept r a b)
    (hr : r ∉ reads) : a.project reads = b.project reads := by
  apply List.map_congr_left
  intro q hq
  exact h.2 q (fun he => hr (he ▸ hq))

private theorem step_enabled_iff {step : Step Reg Value World Event}
    {a b : State Reg Value World} (h : State.AgreeExcept r a b)
    (hp : a.project step.reads = b.project step.reads) :
    step.Enabled a ↔ step.Enabled b := by
  simp only [Step.Enabled, h.1, hp]

private theorem step_observe_eq {step : Step Reg Value World Event}
    {a b : State Reg Value World} (h : State.AgreeExcept r a b)
    (hp : a.project step.reads = b.project step.reads) :
    step.observe a = step.observe b := by
  simp only [Step.observe, h.1, hp]

private theorem step_run_agree {step : Step Reg Value World Event}
    {a b : State Reg Value World} (h : State.AgreeExcept r a b)
    (hp : a.project step.reads = b.project step.reads) :
    State.AgreeExcept r (step.run a) (step.run b) := by
  constructor
  · simp only [Step.run, h.1, hp]
  · intro q hq
    simp only [Step.run, h.1, hp]
    cases step.writes q with
    | none => exact h.2 q hq
    | some _ => rfl

private theorem step_run_overwrite {step : Step Reg Value World Event}
    {a b : State Reg Value World} (h : State.AgreeExcept r a b)
    (hp : a.project step.reads = b.project step.reads) {f}
    (hw : step.writes r = some f) : step.run a = step.run b := by
  apply State.ext
  · funext q
    simp only [Step.run, h.1, hp]
    cases hq : step.writes q with
    | none =>
      exact h.2 q (fun he => by subst q; rw [hw] at hq; cases hq)
    | some _ => rfl
  · exact (step_run_agree h hp).1

/-- A reachable execution starting from `a` can be matched from `b` whenever
only a dead register differs. Before a definite overwrite the two runs agree
on the step's inputs and ambient state; at the overwrite they agree in full. -/
theorem run_preserves_dead_register_observations {cfg : CFG Point Reg Value World Event}
    (run : cfg.Run p a finish last steps obs) (hdead : ¬cfg.Live r p)
    (h : State.AgreeExcept r a b) :
    ∃ last', cfg.Run p b finish last' steps obs ∧ State.AgreeExcept r last last' := by
  induction run generalizing b with
  | nil => exact ⟨b, .nil, h⟩
  | @cons p step q a finish last steps obs he hen tail ih =>
    have hp := project_eq h (fun hr => hdead (.read he hr) : r ∉ step.reads)
    have hen' := (step_enabled_iff h hp).1 hen
    have ho := step_observe_eq h hp
    rw [ho]
    cases hw : step.writes r with
    | none =>
      have ⟨last', tail', ha⟩ := ih (fun hl => hdead (.later he hw hl)) (step_run_agree h hp)
      exact ⟨last', .cons he hen' tail', ha⟩
    | some f =>
      rw [step_run_overwrite h hp hw] at tail
      exact ⟨last, .cons he hen' tail, ⟨rfl, fun _ _ => rfl⟩⟩

private theorem write_agree [DecidableEq Reg] (s : State Reg Value World) (r : Reg) (v : Value) :
    State.AgreeExcept r (s.write r v) s :=
  ⟨rfl, fun _ h => ite_eq_right h⟩

/-- Deleting the single register update preserves every reachable suffix's
ordered observations, its final control point and ambient state, and all
other final registers. The prefix and any computation of the already-evaluated
value `v` are unchanged. Fault snapshots, omitted call/exit inputs, and other
unmodeled dependence on the register bank are not covered. -/
theorem dead_write_elimination [DecidableEq Reg] {cfg : CFG Point Reg Value World Event}
    (hdead : ¬cfg.Live r p) (run : cfg.Run p (s.write r v) finish last steps obs) :
    ∃ last', cfg.Run p s finish last' steps obs ∧ State.AgreeExcept r last last' :=
  run_preserves_dead_register_observations run hdead (write_agree s r v)

/-- The deletion cannot introduce additional observation traces, either. -/
theorem dead_write_trace_iff [DecidableEq Reg] {cfg : CFG Point Reg Value World Event}
    {s : State Reg Value World} {v : Value} (hdead : ¬cfg.Live r p) :
    (∃ last, cfg.Run p (s.write r v) finish last steps obs) ↔
      (∃ last, cfg.Run p s finish last steps obs) := by
  constructor
  · rintro ⟨last, run⟩
    obtain ⟨last', run', _⟩ := dead_write_elimination hdead run
    exact ⟨last', run'⟩
  · rintro ⟨last, run⟩
    obtain ⟨last', run', _⟩ :=
      run_preserves_dead_register_observations run hdead (write_agree s r v).symm
    exact ⟨last', run'⟩

private theorem replay_after_first_overwrite {cfg : CFG Point Reg Value World Event}
    (run : cfg.Run p a finish last steps obs) (first : OverwritesFirst r steps)
    (h : State.AgreeExcept r a b) : cfg.Run p b finish last steps obs := by
  induction run generalizing b with
  | nil => cases first
  | @cons p step q a finish last steps obs he hen tail ih =>
    have replay (hr : r ∉ step.reads) (tail' : cfg.Run q (step.run b) finish last steps obs) :
        cfg.Run p b finish last (step :: steps) (step.observe a :: obs) := by
      have hp := project_eq h hr
      rw [step_observe_eq h hp]
      exact .cons he ((step_enabled_iff h hp).1 hen) tail'
    cases first with
    | here hr hw =>
      apply replay hr
      rw [← step_run_overwrite h (project_eq h hr) hw]
      exact tail
    | later hr _ rest =>
      exact replay hr (ih rest (step_run_agree h (project_eq h hr)))

/-- Changing the pre-call value of `r` preserves exactly the normal-return
executions: same enabled path, same register inputs and memory/event trace,
and the same whole final state (including `r` itself). This is not a license
to remove observations on paths that do not return normally; an all-prefix
optimization must also rule out pre-overwrite reads on those paths. -/
theorem must_overwrite_liveness_transfer {cfg : CFG Point Reg Value World Event}
    (mustOverwrite : cfg.MustOverwriteOnReturn r entry normalReturn)
    (h : State.AgreeExcept r a b) (returns : normalReturn finish) :
    cfg.Run entry a finish last steps obs ↔ cfg.Run entry b finish last steps obs :=
  ⟨fun run => replay_after_first_overwrite run (mustOverwrite run returns) h,
    fun run => replay_after_first_overwrite run (mustOverwrite run returns) h.symm⟩

def CFG.restrict (cfg : CFG Point Reg Value World Event)
    (keep : Point → Step Reg Value World Event → Point → Prop) :
    CFG Point Reg Value World Event :=
  ⟨fun p step q => cfg.edge p step q ∧ keep p step q⟩

/-- A local certificate for dropping edges. In every state covered by an
inductive invariant, an enabled edge must be kept, and its successor must
satisfy the invariant. The entry guard alone must establish this invariant. -/
structure CFG.GuardedPruning (cfg : CFG Point Reg Value World Event)
    (keep : Point → Step Reg Value World Event → Point → Prop)
    (entry : Point) (guard : State Reg Value World → Prop) where
  invariant : Point → State Reg Value World → Prop
  entry_valid : ∀ {s}, guard s → invariant entry s
  keeps : ∀ {p s step q}, invariant p s → cfg.edge p step q → step.Enabled s → keep p step q
  preserves : ∀ {p s step q}, invariant p s → cfg.edge p step q → step.Enabled s →
    invariant q (step.run s)

theorem CFG.GuardedPruning.replay {cfg : CFG Point Reg Value World Event}
    {guard : State Reg Value World → Prop}
    (certificate : cfg.GuardedPruning keep entry guard)
    (hguard : guard initial) (run : cfg.Run entry initial finish last steps obs) :
    (cfg.restrict keep).Run entry initial finish last steps obs := by
  have replayFrom {p s finish last steps obs} (run : cfg.Run p s finish last steps obs)
      (valid : certificate.invariant p s) : (cfg.restrict keep).Run p s finish last steps obs := by
    induction run with
    | nil => exact .nil
    | cons edge enabled _ ih =>
      exact .cons ⟨edge, certificate.keeps valid edge enabled⟩ enabled
        (ih (certificate.preserves valid edge enabled))
  exact replayFrom run (certificate.entry_valid hguard)

/-- A conditional covered transfer relation over the initial state, reached
point, final state, and observation trace. Every enabled finite prefix from
every entry state satisfying `guard` must be covered, not just one execution
or the paths that return normally. In particular every memory observation in
the trace, in its original order, is available to the summary relation. -/
def CFG.Covers (cfg : CFG Point Reg Value World Event) (entry : Point)
    (guard : State Reg Value World → Prop)
    (transfer : State Reg Value World → Point → State Reg Value World →
      List (Observation Value World Event) → Prop) : Prop :=
  ∀ {initial finish last steps obs}, guard initial →
    cfg.Run entry initial finish last steps obs → transfer initial finish last obs

/-- A summary proved on the restricted callee is sound at a call site whose
entry states establish `arg = constant`: the pruning certificate transports
every reachable original execution, with all observations intact, into the
restricted graph. Without that caller proof the specialization does not apply. -/
theorem constant_argument_specialization {cfg : CFG Point Reg Value World Event}
    (certificate : cfg.GuardedPruning keep entry (fun s => s.regs arg = constant))
    (specialized : (cfg.restrict keep).Covers entry (fun s => s.regs arg = constant) transfer)
    {caller : State Reg Value World → Prop}
    (caller_guard : ∀ {s}, caller s → s.regs arg = constant) :
    cfg.Covers entry caller transfer := by
  intro initial finish last steps obs hcaller run
  have hguard := caller_guard hcaller
  exact specialized hguard (certificate.replay hguard run)

end IRRegisters
