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

structure Observation (Value Event : Type) where
  kind : Kind
  inputs : List Value
  event : Event

/-- A step first reads its declared registers, then updates its definite
writes. Enablement (including branch targets), the ambient state (e.g.
memory), and events may depend on the old ambient state and these reads only.
Registers not definitely written are preserved by this step. An opaque
observer must declare all registers it can see, or remain outside this model. -/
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
    Observation Value Event :=
  let input := s.project step.reads
  ⟨step.kind, input, (step.effect s.world input).2⟩

structure CFG (Point Reg Value World Event : Type) where
  edge : Point → Step Reg Value World Event → Point → Prop

/-- Finite reachable executions, from the supplied entry state. Observations
are in execution order; an ABI exit must be represented by an explicit step
whose reads project the exposed registers. Ending a prefix is not an exit. -/
inductive CFG.Run (cfg : CFG Point Reg Value World Event) :
    Point → State Reg Value World → Point → State Reg Value World →
      List (Observation Value Event) → Prop
  | nil : cfg.Run p s p s []
  | cons : cfg.edge p step q → step.Enabled s → cfg.Run q (step.run s) f last obs →
      cfg.Run p s f last (step.observe s :: obs)

/-- Backwards may-liveness. A read counts before writes of the same step;
propagation from a later read stops only at a definite overwrite. Edge
feasibility is ignored here, so unreachability is never needed to kill a read. -/
inductive CFG.Live (cfg : CFG Point Reg Value World Event) (r : Reg) : Point → Prop
  | read : cfg.edge p step q → r ∈ step.reads → cfg.Live r p
  | later : cfg.edge p step q → step.writes r = none → cfg.Live r q → cfg.Live r p

private theorem project_eq {reads : List Reg} (h : State.AgreeExcept r a b)
    (hr : r ∉ reads) : a.project reads = b.project reads := by
  apply List.map_congr_left
  intro q hq
  exact h.2 q (fun he => hr (he ▸ hq))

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
  have ha := step_run_agree h hp
  apply State.ext
  · funext q
    by_cases hq : q = r
    · subst q
      simp only [Step.run, hw, h.1, hp]
    · exact ha.2 q hq
  · exact ha.1

/-- A reachable execution starting from `a` can be matched from `b` whenever
only a dead register differs. Before a definite overwrite the two runs agree
on the step's inputs and ambient state; at the overwrite they agree in full. -/
theorem run_preserves_dead_register_observations {cfg : CFG Point Reg Value World Event}
    (run : cfg.Run p a finish last obs) (hdead : ¬cfg.Live r p) (h : State.AgreeExcept r a b) :
    ∃ last', cfg.Run p b finish last' obs ∧ State.AgreeExcept r last last' := by
  induction run generalizing b with
  | nil => exact ⟨b, .nil, h⟩
  | @cons p step q a finish last obs he hen tail ih =>
    have hp := project_eq h (fun hr => hdead (.read he hr) : r ∉ step.reads)
    have hen' : step.Enabled b := by simpa only [Step.Enabled, h.1, hp] using hen
    have ho : step.observe a = step.observe b := by simp only [Step.observe, h.1, hp]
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
    (hdead : ¬cfg.Live r p) (run : cfg.Run p (s.write r v) finish last obs) :
    ∃ last', cfg.Run p s finish last' obs ∧ State.AgreeExcept r last last' :=
  run_preserves_dead_register_observations run hdead (write_agree s r v)

/-- The deletion cannot introduce additional observation traces, either. -/
theorem dead_write_trace_iff [DecidableEq Reg] {cfg : CFG Point Reg Value World Event}
    {s : State Reg Value World} {v : Value} (hdead : ¬cfg.Live r p) :
    (∃ last, cfg.Run p (s.write r v) finish last obs) ↔ (∃ last, cfg.Run p s finish last obs) := by
  constructor
  · rintro ⟨last, run⟩
    obtain ⟨last', run', _⟩ := dead_write_elimination hdead run
    exact ⟨last', run'⟩
  · rintro ⟨last, run⟩
    have h := write_agree s r v
    obtain ⟨last', run', _⟩ :=
      run_preserves_dead_register_observations run hdead ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩
    exact ⟨last', run'⟩

end IRRegisters
