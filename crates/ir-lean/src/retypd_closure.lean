import Lean

set_option warningAsError true

namespace RetypdHorn

inductive Access where
  | load
  | store

/-- `Key` is the exact (offset, width, byte order) label; access is a separate coordinate. -/
abbrev FieldEdge (Node : Type u) (Key : Type w) := Node → Access → Key → Node → Prop

/-- Only the base of `SuperField` may be quotiented. Values and both endpoints of
    `Sub` and `Variance` are always original nodes. -/
inductive Fact (Node : Type u) (Base : Type v) (Key : Type w) where
  | sub : Node → Node → Fact Node Base Key
  | variance : Node → Node → Fact Node Base Key
  | superField : Base → Access → Key → Node → Fact Node Base Key

variable {Node : Type u} {Base : Type v} {Key : Type w}

/-- The two extensional inputs are generating `Sub` and observed `FieldEdge`.
    After `seed`, these are the six Horn rules, with no transitivity rule for `Sub`. -/
inductive Derives (base : Node → Base) (seedSub : Node → Node → Prop)
    (field : FieldEdge Node Key) : Fact Node Base Key → Prop where
  | seed {a b} : seedSub a b → Derives base seedSub field (.sub a b)
  | observe {a k l x} : field a k l x → Derives base seedSub field (.superField (base a) k l x)
  | inherit {a b k l x} : Derives base seedSub field (.sub a b) →
      Derives base seedSub field (.superField (base b) k l x) →
      Derives base seedSub field (.superField (base a) k l x)
  | load {a l x y} : field a .load l x →
      Derives base seedSub field (.superField (base a) .load l y) → x ≠ y →
      Derives base seedSub field (.variance x y)
  | store {a l x y} : field a .store l x →
      Derives base seedSub field (.superField (base a) .store l y) → x ≠ y →
      Derives base seedSub field (.variance y x)
  | bridge {p l x y} : Derives base seedSub field (.superField p .store l x) →
      Derives base seedSub field (.superField p .load l y) → x ≠ y →
      Derives base seedSub field (.variance x y)
  | feedback {a b} : Derives base seedSub field (.variance a b) →
      Derives base seedSub field (.sub a b)

structure Closed (base : Node → Base) (seedSub : Node → Node → Prop)
    (field : FieldEdge Node Key) (holds : Fact Node Base Key → Prop) : Prop where
  seed : ∀ {a b}, seedSub a b → holds (.sub a b)
  observe : ∀ {a k l x}, field a k l x → holds (.superField (base a) k l x)
  inherit : ∀ {a b k l x}, holds (.sub a b) → holds (.superField (base b) k l x) →
    holds (.superField (base a) k l x)
  load : ∀ {a l x y}, field a .load l x → holds (.superField (base a) .load l y) →
    x ≠ y → holds (.variance x y)
  store : ∀ {a l x y}, field a .store l x → holds (.superField (base a) .store l y) →
    x ≠ y → holds (.variance y x)
  bridge : ∀ {p l x y}, holds (.superField p .store l x) → holds (.superField p .load l y) →
    x ≠ y → holds (.variance x y)
  feedback : ∀ {a b}, holds (.variance a b) → holds (.sub a b)

theorem horn_closed (base : Node → Base) (seedSub : Node → Node → Prop)
    (field : FieldEdge Node Key) : Closed base seedSub field (Derives base seedSub field) :=
  ⟨Derives.seed, Derives.observe, Derives.inherit, Derives.load, Derives.store,
   Derives.bridge, Derives.feedback⟩

theorem horn_least {base : Node → Base} {seedSub : Node → Node → Prop}
    {field : FieldEdge Node Key} {holds : Fact Node Base Key → Prop}
    (model : Closed base seedSub field holds) {f} (h : Derives base seedSub field f) : holds f := by
  induction h with
  | seed edge => exact model.seed edge
  | observe edge => exact model.observe edge
  | inherit _ _ sub superField => exact model.inherit sub superField
  | load edge _ ne superField => exact model.load edge superField ne
  | store edge _ ne superField => exact model.store edge superField ne
  | bridge _ _ ne storeField loadField => exact model.bridge storeField loadField ne
  | feedback _ variance => exact model.feedback variance

abbrev SolvedSub (seedSub : Node → Node → Prop) (field : FieldEdge Node Key) (a b : Node) : Prop :=
  Derives id seedSub field (.sub a b)

/-- Reachability is used to carry projections, not to manufacture `Sub` facts. -/
inductive Reach (sub : Node → Node → Prop) : Node → Node → Prop where
  | refl (a) : Reach sub a a
  | step {a b c} : sub a b → Reach sub b c → Reach sub a c

theorem Reach.trans {sub : Node → Node → Prop} {a b c : Node}
    (ab : Reach sub a b) (bc : Reach sub b c) : Reach sub a c := by
  induction ab with
  | refl => exact bc
  | step edge _ ih => exact .step edge (ih bc)

theorem Reach.mono {sub sub' : Node → Node → Prop} (h : ∀ {a b}, sub a b → sub' a b)
    {a b} (r : Reach sub a b) : Reach sub' a b := by
  induction r with
  | refl => exact .refl _
  | step edge _ ih => exact .step (h edge) ih

def mutualReach (sub : Node → Node → Prop) : Setoid Node where
  r a b := Reach sub a b ∧ Reach sub b a
  iseqv := ⟨fun a => ⟨.refl a, .refl a⟩, fun h => ⟨h.2, h.1⟩,
    fun ab bc => ⟨ab.1.trans bc.1, bc.2.trans ab.2⟩⟩

private theorem transport {seedSub : Node → Node → Prop} {field : FieldEdge Node Key}
    {a b : Node} {k l x} (r : Reach (SolvedSub seedSub field) a b)
    (h : Derives id seedSub field (.superField b k l x)) :
    Derives id seedSub field (.superField a k l x) := by
  induction r with
  | refl => exact h
  | step edge _ ih => exact .inherit edge (ih h)

theorem mutual_observations {seedSub : Node → Node → Prop} {field : FieldEdge Node Key}
    {a b : Node} (ab : Reach (SolvedSub seedSub field) a b)
    (ba : Reach (SolvedSub seedSub field) b a) :
    (∀ n, Reach (SolvedSub seedSub field) a n ↔ Reach (SolvedSub seedSub field) b n) ∧
    (∀ n, Reach (SolvedSub seedSub field) n a ↔ Reach (SolvedSub seedSub field) n b) ∧
    (∀ k l x, Derives id seedSub field (.superField a k l x) ↔
      Derives id seedSub field (.superField b k l x)) :=
  ⟨fun _ => ⟨ba.trans, ab.trans⟩,
   fun _ => ⟨fun r => r.trans ab, fun r => r.trans ba⟩,
   fun _ _ _ => ⟨transport ba, transport ab⟩⟩

def Fact.mapBase (base : Node → Base) : Fact Node Node Key → Fact Node Base Key
  | .sub a b => .sub a b
  | .variance a b => .variance a b
  | .superField a k l x => .superField (base a) k l x

private theorem map_derives {base : Node → Base} {seedSub : Node → Node → Prop}
    {field : FieldEdge Node Key} {f : Fact Node Node Key} (h : Derives id seedSub field f) :
    Derives base seedSub field (f.mapBase base) := by
  induction h with
  | seed edge => exact .seed edge
  | observe edge => exact .observe edge
  | inherit _ _ sub superField => exact .inherit sub superField
  | load edge _ ne superField => exact .load edge superField ne
  | store edge _ ne superField => exact .store edge superField ne
  | bridge _ _ ne storeField loadField => exact .bridge storeField loadField ne
  | feedback _ variance => exact .feedback variance

private def Reflect (base : Node → Base) (seedSub : Node → Node → Prop)
    (field : FieldEdge Node Key) : Fact Node Base Key → Prop
  | .sub a b => Derives id seedSub field (.sub a b)
  | .variance a b => Derives id seedSub field (.variance a b)
  | .superField p k l x => ∀ a, base a = p → Derives id seedSub field (.superField a k l x)

private theorem reflect_closed {base : Node → Base} {seedSub : Node → Node → Prop}
    {field : FieldEdge Node Key} (onto : ∀ p, ∃ a, base a = p)
    (same : ∀ {a b}, base a = base b → Reach (SolvedSub seedSub field) a b) :
    Closed base seedSub field (Reflect base seedSub field) where
  seed edge := Derives.seed edge
  observe edge a ha := transport (same ha) (Derives.observe edge)
  inherit {_ _ _ _ _} sub superField a ha :=
    transport (same ha) (Derives.inherit sub (superField _ rfl))
  load edge superField ne := Derives.load edge (superField _ rfl) ne
  store edge superField ne := Derives.store edge (superField _ rfl) ne
  bridge {p _ _ _} storeField loadField ne := by
    obtain ⟨a, ha⟩ := onto p
    exact Derives.bridge (storeField a ha) (loadField a ha) ne
  feedback variance := Derives.feedback variance

/-- Merging bases is safe whenever every pair merged is mutually reachable via
    sound `Sub` edges. These may include variance-derived edges. -/
theorem base_invariance {base : Node → Base} {seedSub : Node → Node → Prop}
    {field : FieldEdge Node Key} (onto : ∀ p, ∃ a, base a = p)
    (same : ∀ {a b}, base a = base b → Reach (SolvedSub seedSub field) a b)
    (f : Fact Node Node Key) :
    Derives base seedSub field (f.mapBase base) ↔ Derives id seedSub field f := by
  refine ⟨?_, map_derives⟩
  intro h
  have reflected := horn_least (reflect_closed onto same) h
  cases f with
  | sub => exact reflected
  | variance => exact reflected
  | superField a => exact reflected a rfl

/-- The SCC quotient of any sound set of edges preserves and reflects every
    original fact, with only the base coordinate mapped. A dynamically discovered
    subset of the solved `Sub` is sufficient; it need not already be closed. -/
theorem scc_quotient_invariance {seedSub links : Node → Node → Prop}
    {field : FieldEdge Node Key} (sound : ∀ {a b}, links a b → SolvedSub seedSub field a b)
    (f : Fact Node Node Key) :
    Derives (Quotient.mk (mutualReach links)) seedSub field
      (f.mapBase (Quotient.mk (mutualReach links))) ↔ Derives id seedSub field f :=
  base_invariance (fun p => Quotient.inductionOn p (fun a => ⟨a, rfl⟩))
    (fun h => (Quotient.exact (s := mutualReach links) h).1.mono sound) f

abbrev AtKey (field : FieldEdge Node Key) (l : Key) := fun a k x => field a k l x

/-- With `Sub` fixed, inheritance depends on reachability and a single observation
    of the same access and exact key. -/
def FixedSuper (sub : Node → Node → Prop) (observed : Node → Access → Node → Prop)
    (a : Node) (k : Access) (x : Node) : Prop :=
  ∃ b, Reach sub a b ∧ observed b k x

inductive FixedVariance (sub : Node → Node → Prop) (observed : Node → Access → Node → Prop) :
    Node → Node → Prop where
  | load {a x y} : observed a .load x → FixedSuper sub observed a .load y → x ≠ y →
    FixedVariance sub observed x y
  | store {a x y} : observed a .store x → FixedSuper sub observed a .store y → x ≠ y →
    FixedVariance sub observed y x
  | bridge {a x y} : FixedSuper sub observed a .store x → FixedSuper sub observed a .load y →
    x ≠ y → FixedVariance sub observed x y

private theorem FixedSuper.mono {sub sub' : Node → Node → Prop}
    {left right : Node → Access → Node → Prop} (edges : ∀ {a b}, sub a b → sub' a b)
    (obs : ∀ {a k x}, left a k x → right a k x) {a k x}
    (h : FixedSuper sub left a k x) : FixedSuper sub' right a k x := by
  obtain ⟨b, reach, edge⟩ := h
  exact ⟨b, reach.mono edges, obs edge⟩

private theorem FixedVariance.mono {sub sub' : Node → Node → Prop}
    {left right : Node → Access → Node → Prop} (edges : ∀ {a b}, sub a b → sub' a b)
    (obs : ∀ {a k x}, left a k x → right a k x) {x y}
    (h : FixedVariance sub left x y) : FixedVariance sub' right x y := by
  cases h with
  | load edge superField ne => exact .load (obs edge) (superField.mono edges obs) ne
  | store edge superField ne => exact .store (obs edge) (superField.mono edges obs) ne
  | bridge storeField loadField ne =>
    exact .bridge (storeField.mono edges obs) (loadField.mono edges obs) ne

/-- At fixed `Sub`, changing observations at other keys changes neither inherited
    fields nor variance witnesses at this key. Other keys can still affect the
    solved `Sub` through variance feedback. -/
theorem key_locality {sub sub' : Node → Node → Prop} {left right : FieldEdge Node Key}
    (sameSub : ∀ a b, sub a b ↔ sub' a b) (l : Key)
    (sameKey : ∀ a k x, left a k l x ↔ right a k l x) :
    (∀ a k x, FixedSuper sub (AtKey left l) a k x ↔ FixedSuper sub' (AtKey right l) a k x) ∧
    (∀ x y, FixedVariance sub (AtKey left l) x y ↔ FixedVariance sub' (AtKey right l) x y) := by
  have subForward : ∀ {a b}, sub a b → sub' a b := fun h => (sameSub _ _).mp h
  have subBackward : ∀ {a b}, sub' a b → sub a b := fun h => (sameSub _ _).mpr h
  have fieldForward : ∀ {a k x}, AtKey left l a k x → AtKey right l a k x :=
    fun h => (sameKey _ _ _).mp h
  have fieldBackward : ∀ {a k x}, AtKey right l a k x → AtKey left l a k x :=
    fun h => (sameKey _ _ _).mpr h
  exact ⟨fun _ _ _ => ⟨FixedSuper.mono subForward fieldForward,
    FixedSuper.mono subBackward fieldBackward⟩,
    fun _ _ => ⟨FixedVariance.mono subForward fieldForward,
      FixedVariance.mono subBackward fieldBackward⟩⟩

private theorem derive_super {seedSub : Node → Node → Prop} {field : FieldEdge Node Key}
    {a k l x} (h : FixedSuper (SolvedSub seedSub field) (AtKey field l) a k x) :
    Derives id seedSub field (.superField a k l x) := by
  obtain ⟨_, reach, edge⟩ := h
  exact transport reach (.observe edge)

private theorem derive_variance {seedSub : Node → Node → Prop} {field : FieldEdge Node Key}
    {l x y} (h : FixedVariance (SolvedSub seedSub field) (AtKey field l) x y) :
    Derives id seedSub field (.variance x y) := by
  cases h with
  | load edge superField ne => exact .load edge (derive_super superField) ne
  | store edge superField ne => exact .store edge (derive_super superField) ne
  | bridge storeField loadField ne =>
    exact .bridge (derive_super storeField) (derive_super loadField) ne

private def Keywise (seedSub : Node → Node → Prop) (field : FieldEdge Node Key) :
    Fact Node Node Key → Prop
  | .sub a b => SolvedSub seedSub field a b
  | .superField a k l x => FixedSuper (SolvedSub seedSub field) (AtKey field l) a k x
  | .variance x y => ∃ l, FixedVariance (SolvedSub seedSub field) (AtKey field l) x y

private theorem keywise_closed (seedSub : Node → Node → Prop) (field : FieldEdge Node Key) :
    Closed id seedSub field (Keywise seedSub field) where
  seed edge := Derives.seed edge
  observe edge := ⟨_, .refl _, edge⟩
  inherit sub superField := by
    obtain ⟨b, reach, edge⟩ := superField
    exact ⟨b, .step sub reach, edge⟩
  load edge superField ne := ⟨_, .load edge superField ne⟩
  store edge superField ne := ⟨_, .store edge superField ne⟩
  bridge storeField loadField ne := ⟨_, .bridge storeField loadField ne⟩
  feedback variance := by
    obtain ⟨_, proof⟩ := variance
    exact Derives.feedback (derive_variance proof)

theorem super_iff_keywise {seedSub : Node → Node → Prop} {field : FieldEdge Node Key}
    {a k l x} : Derives id seedSub field (.superField a k l x) ↔
    FixedSuper (SolvedSub seedSub field) (AtKey field l) a k x :=
  ⟨horn_least (keywise_closed seedSub field), derive_super⟩

theorem variance_iff_keywise {seedSub : Node → Node → Prop} {field : FieldEdge Node Key} {x y} :
    Derives id seedSub field (.variance x y) ↔
    ∃ l, FixedVariance (SolvedSub seedSub field) (AtKey field l) x y :=
  ⟨horn_least (keywise_closed seedSub field), fun ⟨_, h⟩ => derive_variance h⟩

/-- The inherited fields of complete solves agree at an unchanged key if their
    solved `Sub` relations (including variance feedback) agree. -/
theorem solved_super_key_locality {seedSub seedSub' : Node → Node → Prop}
    {left right : FieldEdge Node Key}
    (sameSub : ∀ a b, SolvedSub seedSub left a b ↔ SolvedSub seedSub' right a b)
    (l : Key) (sameKey : ∀ a k x, left a k l x ↔ right a k l x) (a : Node) (k : Access) (x : Node) :
    Derives id seedSub left (.superField a k l x) ↔ Derives id seedSub' right (.superField a k l x) :=
  super_iff_keywise.trans (((key_locality sameSub l sameKey).1 a k x).trans super_iff_keywise.symm)

namespace OneWay

inductive N where
  | child
  | parent
  | valueL
  | valueR

def seed (a b : N) : Prop := a = .child ∧ b = .parent

def field : FieldEdge N Unit := fun a k _ x =>
  k = .load ∧ ((a = .child ∧ x = .valueL) ∨ (a = .parent ∧ x = .valueR))

def merge : N → N
  | .parent => .child
  | a => a

/-- A closed upper bound for the unmerged least closure. The child's load
    inherits the parent's; the parent does not inherit the child's. -/
private def model : Fact N N Unit → Prop
  | .sub a b => seed a b ∨ (a = .valueL ∧ b = .valueR)
  | .variance a b => a = .valueL ∧ b = .valueR
  | .superField a k _ x => k = .load ∧
      ((a = .child ∧ (x = .valueL ∨ x = .valueR)) ∨ (a = .parent ∧ x = .valueR))

private theorem model_closed : Closed id seed field model where
  seed edge := Or.inl edge
  observe := by
    intro a k l x edge
    rcases edge with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [model]
  inherit := by
    intro a b k l x sub superField
    rcases sub with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [model]
  load := by
    intro a l x y edge superField ne
    rcases edge.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have possible : y = .valueL ∨ y = .valueR := by simpa [model] using superField
      exact possible.elim (fun h => (ne h.symm).elim) (fun h => ⟨rfl, h⟩)
    · have only : y = .valueR := by simpa [model] using superField
      exact (ne only.symm).elim
  store edge _ _ := by
    cases edge.1
  bridge storeField _ _ := by
    simp [model] at storeField
  feedback variance := Or.inr variance

end OneWay

open OneWay in
/-- Collapsing just the endpoints of a one-way edge introduces spurious reverse
    load variance. In particular, it adds an original-node `Sub` edge by feedback. -/
theorem one_way_merge_counterexample :
    Reach (SolvedSub seed field) .child .parent ∧ ¬ Reach (SolvedSub seed field) .parent .child ∧
    merge .child = merge .parent ∧
    ¬ SolvedSub seed field .valueR .valueL ∧ Derives merge seed field (.sub .valueR .valueL) := by
  refine ⟨.step (.seed ⟨rfl, rfl⟩) (.refl _), ?_, rfl, ?_, ?_⟩
  · intro reverse
    cases reverse with
    | step edge _ =>
      have bad : OneWay.model (.sub .parent _) := horn_least OneWay.model_closed edge
      exact bad.elim (fun h => N.noConfusion h.1) (fun h => N.noConfusion h.1)
  · intro h
    have bad : OneWay.model (.sub .valueR .valueL) := horn_least OneWay.model_closed h
    exact bad.elim (fun h => N.noConfusion h.1) (fun h => N.noConfusion h.1)
  · have observedChild : field .child .load () .valueL := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    have observedParent : field .parent .load () .valueR := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    have superField := Derives.observe (base := merge) (seedSub := seed) observedChild
    exact .feedback (Derives.load observedParent superField (by intro h; cases h))

end RetypdHorn
