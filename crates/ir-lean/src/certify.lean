namespace CustomIR

structure ScalarFact where
  id : Nat
  width : Nat
  zero : Nat
  one : Nat
  lo : Nat
  hi : Nat
  slo : Int
  shi : Int

inductive OrderRel where
  | ult | ule | slt | sle | eq | ne

structure RelFact where
  lhs : Nat
  rhs : Nat
  rel : OrderRel

structure BlockCert where
  reachable : Bool
  facts : List ScalarFact
  relations : List RelFact

abbrev Certificate := List BlockCert

/-- SSA storage. Undeclared slots cannot be read; declared slots are interpreted at
    their declared widths. Before the first assignment a slot has an arbitrary
    value. This overapproximates ill-scoped code without weakening valid SSA code. -/
abbrev BlockState := Nat → Nat

private def mkWord (width value : Nat) : Word := ⟨width, BitVec.ofNat width value⟩

private theorem mkWord_self (w : Word) : mkWord w.width w.bits.toNat = w := by
  cases w
  simp [mkWord]

def declarations (fn : Function) : List Binding :=
  fn.params ++ fn.blocks.flatMap (fun b => b.params ++ b.insts.flatMap Inst.results)

def widthAt (ds : List Binding) (id : Nat) : Option Nat :=
  (ds.find? fun b => b.id == id).map Binding.width

def readOperand (ds : List Binding) (s : BlockState) : Operand → Option Word
  | .value id => (widthAt ds id).map (fun width => mkWord width (s id))
  | .imm bits => some ⟨_, bits⟩

def readOperands (ds : List Binding) (s : BlockState) (args : List Operand) :
    Option (List Word) := args.mapM (readOperand ds s)

private abbrev PartialState := List (Nat × Word)

private def lookupWord (id : Nat) : PartialState → Option Word
  | [] => none
  | (key, w) :: xs => if key = id then some w else lookupWord id xs

private def writes (bs : List Binding) (ws : List Word) : PartialState :=
  (bs.map Binding.id).zip ws

def install (s : BlockState) (bs : List Binding) (ws : List Word) : BlockState :=
  fun id => ((lookupWord id (writes bs ws)).map fun w => w.bits.toNat).getD (s id)

def widthsMatch (bs : List Binding) (ws : List Word) : Prop :=
  ws.map Word.width = bs.map Binding.width

/-- Instructions read all operands before writing any result. Where the pure
    evaluator gives no semantics, each result may be any word of its declared
    width (including correlated results, since all tuples are permitted). -/
inductive ExecBody (ds : List Binding) : List Inst → BlockState → BlockState → Prop where
  | nil : ExecBody ds [] s s
  | cons {i : Inst} {is : List Inst} {before after : BlockState} {args results : List Word}
      (read : readOperands ds before i.args = some args)
      (eval : evalPure i.op args = none ∨ evalPure i.op args = some results)
      (widths : widthsMatch i.results results)
      (tail : ExecBody ds is (install before i.results results) after) :
      ExecBody ds (i :: is) before after

inductive BlockOutcome where
  | next (edge : Edge)
  | returned (values : List Word)

def runTerm (ds : List Binding) (returns : List Nat) (s : BlockState) :
    Term → Option BlockOutcome
  | .jump e => some (.next e)
  | .branchIf cond yes no => do
      let bit ← readOperand ds s cond
      if bit.width = 1 then
        some (.next (if bit.bits.toNat = 1 then yes else no))
      else none
  | .ret vs => do
      let xs ← readOperands ds s vs
      if xs.map Word.width = returns then some (.returned xs) else none
  | .indirectJump .. | .call .. | .trapExit .. => none

/-- Observe the exact return values of a Return terminator. -/
def Returns (fn : Function) (atBlock : Nat) (s : BlockState) (values : List Word) : Prop :=
  ∃ b, fn.blocks[atBlock]? = some b ∧
    runTerm (declarations fn) fn.returns s b.term = some (.returned values)

/-- One step between terminators, with edge arguments read in the old state and
    all destination parameters rebound in parallel before executing its body. -/
inductive BlockStep (fn : Function) : Nat → BlockState → Nat → BlockState → Prop where
  | edge {src dst : Block} {atBlock : Nat} {e : Edge} {before after : BlockState}
      {args : List Word}
      (source : fn.blocks[atBlock]? = some src)
      (control : runTerm (declarations fn) fn.returns before src.term = some (.next e))
      (target : fn.blocks[e.block]? = some dst)
      (read : readOperands (declarations fn) before e.args = some args)
      (widths : widthsMatch dst.params args)
      (body : ExecBody (declarations fn) dst.insts (install before dst.params args) after) :
      BlockStep fn atBlock before e.block after

/-- Reachability is the least closure under all block steps from every input
    tuple, with no bound on path length. -/
inductive ReachesTerm (fn : Function) : Nat → BlockState → Prop where
  | entry {b : Block} {base eventual : BlockState} {args : List Word}
      (entryBlock : fn.blocks[0]? = some b)
      (widths : widthsMatch fn.params args)
      (body : ExecBody (declarations fn) b.insts (install base fn.params args) eventual) :
      ReachesTerm fn 0 eventual
  | step {i j : Nat} {before after : BlockState}
      (prior : ReachesTerm fn i before) (next : BlockStep fn i before j after) :
      ReachesTerm fn j after

def ScalarFact.accepts (f : ScalarFact) (x : Word) : Bool :=
  let u := x.bits.toNat
  let s := x.bits.toInt
  (x.width == f.width) && (0 < f.width) && (f.width ≤ 64) &&
    (u &&& f.zero == 0) && (u &&& f.one == f.one) &&
    (f.lo ≤ u) && (u ≤ f.hi) && (f.slo ≤ s) && (s ≤ f.shi)

def RelFact.accepts (f : RelFact) (x y : Word) : Bool :=
  (x.width == y.width) &&
    match f.rel with
    | .ult => decide (x.bits.toNat < y.bits.toNat)
    | .ule => decide (x.bits.toNat ≤ y.bits.toNat)
    | .slt => decide (x.bits.toInt < y.bits.toInt)
    | .sle => decide (x.bits.toInt ≤ y.bits.toInt)
    | .eq => x.bits.toNat == y.bits.toNat
    | .ne => x.bits.toNat != y.bits.toNat

private inductive Claim where
  | scalar (f : ScalarFact)
  | relation (f : RelFact)

private def Claim.operands : Claim → List Operand
  | .scalar f => [.value f.id]
  | .relation f => [.value f.lhs, .value f.rhs]

private def Claim.accepts : Claim → List Word → Bool
  | .scalar f, [x] => f.accepts x
  | .relation f, [x,y] => f.accepts x y
  | _, _ => false

private def BlockCert.claims (c : BlockCert) : List Claim :=
  c.facts.map Claim.scalar ++ c.relations.map Claim.relation

private def claimHolds (ds : List Binding) (s : BlockState) (c : Claim) : Bool :=
  (readOperands ds s c.operands).any c.accepts

/-- Missing facts impose no restriction. An unreachable marker excludes every
    state, whereas a reachable marker imposes precisely its listed claims. -/
def HoldsAt (fn : Function) (cert : Certificate) (i : Nat) (s : BlockState) : Prop :=
  (cert[i]?.any fun c => c.reachable && c.claims.all (claimHolds (declarations fn) s)) = true

def Covers (fn : Function) (cert : Certificate) : Prop :=
  ∀ i s, ReachesTerm fn i s → HoldsAt fn cert i s

-- Bounded, depth-first universal search. `none` means rejection, including
-- resource exhaustion; successful branches pass on their remaining budget.
private abbrev Check := Nat → Option Nat
private abbrev Explore (α : Type) := (α → Check) → Check

private def done : Check := some
private def reject : Check := fun _ => none

private structure Witness {α : Type} (m : Explore α) (p : α → Prop) : Prop where
  run : ∀ {k g r}, m k g = some r → ∃ a g' r', p a ∧ k a g' = some r'

private theorem Witness.pure {α : Type} {a : α} {p : α → Prop} (h : p a) :
    Witness (fun k => k a) p := ⟨fun hc => ⟨a, _, _, h, hc⟩⟩

private theorem Witness.bind {α β : Type} {m : Explore α} {p : α → Prop}
    {f : α → Explore β} {q : β → Prop}
    (hm : Witness m p) (hf : ∀ a, p a → Witness (f a) q) :
    Witness (fun k => m fun a => f a k) q := by
  constructor
  intro k g r h
  obtain ⟨a, _, _, hp, hnext⟩ := hm.run h
  exact (hf a hp).run hnext

private theorem Witness.mono {α : Type} {m : Explore α} {p q : α → Prop}
    (h : Witness m p) (hsub : ∀ a, p a → q a) : Witness m q := by
  constructor
  intro k g r hc
  obtain ⟨a, g', r', ha, hk⟩ := h.run hc
  exact ⟨a, g', r', hsub a ha, hk⟩

private theorem Witness.reject {α : Type} {p : α → Prop} :
    Witness (fun _ => reject) p := by
  constructor
  intro _ _ _ h
  contradiction

private def forCandidates (k : Nat → Check) : Nat → Check
  | 0 => done
  | n + 1 => fun gas =>
      match gas with
      | 0 => none
      | gas' + 1 => (k n gas').bind (forCandidates k n)

private theorem forCandidates_sound {k : Nat → Check} {n i g r : Nat}
    (hi : i < n) (h : forCandidates k n g = some r) :
    ∃ g' r', k i g' = some r' := by
  induction n generalizing g with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    cases g with
    | zero => contradiction
    | succ g =>
      cases hk : k n g with
      | none => simp [forCandidates, hk] at h
      | some r' =>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | he
        · exact ih hlt (by simpa [forCandidates, hk] using h)
        · subst i
          exact ⟨g, r', hk⟩

private def chooseWord (w : Nat) : Explore Word := fun k =>
  if w ≤ 8 then forCandidates (fun v => k (mkWord w v)) (2 ^ w) else reject

private theorem chooseWord_sound (w : Word) : Witness (chooseWord w.width) (· = w) := by
  constructor
  intro k g r h
  by_cases hw : w.width ≤ 8
  · have hc : forCandidates (fun v => k (mkWord w.width v)) (2 ^ w.width) g = some r := by
      simpa [chooseWord, hw] using h
    obtain ⟨g', r', hr⟩ := forCandidates_sound w.bits.isLt hc
    exact ⟨w, g', r', rfl, by simpa only [mkWord_self] using hr⟩
  · simp [chooseWord, hw, reject] at h

private def chooseRange (width lo hi : Nat) : Explore Word := fun k =>
  if hi - lo < 256 then
    forCandidates (fun offset => k (mkWord width (lo + offset))) (hi - lo + 1)
  else reject

private theorem chooseRange_sound {w : Word} {lo hi : Nat}
    (hl : lo ≤ w.bits.toNat) (hh : w.bits.toNat ≤ hi) :
    Witness (chooseRange w.width lo hi) (· = w) := by
  constructor
  intro k g r h
  by_cases hb : hi - lo < 256
  · have hc : forCandidates (fun v => k (mkWord w.width (lo + v))) (hi - lo + 1) g = some r := by
      simpa [chooseRange, hb] using h
    have ht : w.bits.toNat - lo < hi - lo + 1 := by omega
    obtain ⟨g', r', hr⟩ := forCandidates_sound ht hc
    have he : lo + (w.bits.toNat - lo) = w.bits.toNat := by omega
    exact ⟨w, g', r', rfl, by simpa only [he, mkWord_self] using hr⟩
  · simp [chooseRange, hb, reject] at h

private def Matches (ds : List Binding) (p : PartialState) (s : BlockState) : Prop :=
  ∀ id w, lookupWord id p = some w → readOperand ds s (.value id) = some w

private theorem matches_empty (ds : List Binding) (s : BlockState) : Matches ds [] s := by
  intro _ _ h
  contradiction

private theorem matches_cons {ds p s id w} (h : Matches ds p s)
    (hw : readOperand ds s (.value id) = some w) : Matches ds ((id, w) :: p) s := by
  intro key val hget
  by_cases he : id = key
  · subst key
    have hval : w = val := by simpa [lookupWord] using hget
    simpa [← hval] using hw
  · exact h key val (by simpa [lookupWord, he] using hget)

private def readM (ds : List Binding) (p : PartialState) : Operand → Explore (Word × PartialState)
  | .imm b => fun k => k (⟨_, b⟩, p)
  | .value id => fun k =>
      match lookupWord id p with
      | some w => k (w, p)
      | none =>
        match widthAt ds id with
        | none => reject
        | some width => chooseWord width (fun w => k (w, (id, w) :: p))

private theorem readM_sound {ds p s} (hm : Matches ds p s) (a : Operand) :
    Witness (readM ds p a) (fun (w, p') => readOperand ds s a = some w ∧ Matches ds p' s) := by
  cases a with
  | imm b => apply Witness.pure; exact ⟨rfl, hm⟩
  | value id =>
    cases hp : lookupWord id p with
    | some w =>
      simp only [readM, hp]
      apply Witness.pure
      exact ⟨hm id w hp, hm⟩
    | none =>
      cases hd : widthAt ds id with
      | none => simp only [readM, hp, hd]; exact Witness.reject
      | some width =>
        let w := mkWord width (s id)
        have hw : w.width = width := rfl
        have hs : readOperand ds s (.value id) = some w := by simp [readOperand, hd, w]
        have h := chooseWord_sound w
        rw [hw] at h
        simpa [readM, hp, hd] using h.bind (q := fun (x, p') =>
          readOperand ds s (.value id) = some x ∧ Matches ds p' s) (f := fun x k => k (x, (id, x) :: p))
          (fun x hx => by subst x; apply Witness.pure; exact ⟨hs, matches_cons hm hs⟩)

private def readsM (ds : List Binding) : PartialState → List Operand → Explore (List Word × PartialState)
  | p, [] => fun k => k ([], p)
  | p, a :: as => fun k => readM ds p a (fun (w, p') =>
      readsM ds p' as (fun (ws, p'') => k (w :: ws, p'')))

private theorem readsM_sound {ds p s} (hm : Matches ds p s) (as : List Operand) :
    Witness (readsM ds p as) (fun (ws, p') => readOperands ds s as = some ws ∧ Matches ds p' s) := by
  induction as generalizing p with
  | nil => apply Witness.pure; exact ⟨rfl, hm⟩
  | cons a as ih =>
    apply (readM_sound hm a).bind
    rintro ⟨w,p'⟩ ⟨hw,hp⟩
    apply (ih hp).bind
    rintro ⟨ws,p''⟩ ⟨hws,hp'⟩
    apply Witness.pure
    refine ⟨?_, hp'⟩
    simp only [readOperands, List.mapM_cons, hw] at hws ⊢
    rw [hws]
    rfl

private def fits (ds : List Binding) (bs : List Binding) : Bool :=
  bs.all (fun b => widthAt ds b.id == some b.width)

private theorem lookupWord_append (id : Nat) (ws xs : PartialState) :
    lookupWord id (ws ++ xs) = (lookupWord id ws).or (lookupWord id xs) := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    obtain ⟨j,w⟩ := x
    by_cases h : j = id <;> simp [lookupWord, h, ih]

private theorem writes_width {ds bs ws id w} (hf : fits ds bs = true) (hw : widthsMatch bs ws)
    (h : lookupWord id (writes bs ws) = some w) : widthAt ds id = some w.width := by
  induction bs generalizing ws with
  | nil => contradiction
  | cons b bs ih =>
    cases ws with
    | nil => contradiction
    | cons x ws =>
      have ⟨hbm, hfm⟩ : widthAt ds b.id = some b.width ∧ fits ds bs = true := by
        simpa [fits] using hf
      have ⟨hx, hws⟩ : x.width = b.width ∧ widthsMatch bs ws := by
        simpa [widthsMatch] using hw
      by_cases he : b.id = id
      · have : x = w := by simpa [writes, lookupWord, he] using h
        simpa [← he, ← this, hx] using hbm
      · exact ih hfm hws (by simpa [writes, lookupWord, he] using h)

private theorem matches_install {ds p s bs ws} (hm : Matches ds p s)
    (hf : fits ds bs = true) (hw : widthsMatch bs ws) :
    Matches ds (writes bs ws ++ p) (install s bs ws) := by
  intro id w h
  rw [lookupWord_append] at h
  cases hwrite : lookupWord id (writes bs ws) with
  | none =>
    have hp : lookupWord id p = some w := by simpa [hwrite] using h
    simpa [readOperand, install, hwrite] using hm id w hp
  | some x =>
    have hx : x = w := by simpa [hwrite] using h
    subst x
    have he := writes_width hf hw hwrite
    simp [readOperand, install, hwrite, he, mkWord_self]

private def resultsM : List Binding → Explore (List Word)
  | [] => fun k => k []
  | b :: bs => fun k => chooseWord b.width (fun w => resultsM bs (fun ws => k (w :: ws)))

private theorem resultsM_sound {bs ws} (h : widthsMatch bs ws) :
    Witness (resultsM bs) (· = ws) := by
  induction bs generalizing ws with
  | nil =>
    cases ws with
    | nil => exact Witness.pure rfl
    | cons w ws => contradiction
  | cons b bs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      have ⟨hw, ht⟩ : w.width = b.width ∧ widthsMatch bs ws := by simpa [widthsMatch] using h
      have hc := chooseWord_sound w
      rw [hw] at hc
      change Witness (fun k => chooseWord b.width (fun x => resultsM bs (fun xs => k (x :: xs)))) _
      apply hc.bind
      intro w' he
      subst w'
      exact (ih ht).bind (fun ws' he' => Witness.pure (congrArg (w :: ·) he'))

private def assignM (ds : List Binding) (p : PartialState) (bs : List Binding) (ws : List Word) :
    Explore PartialState := fun k =>
  if fits ds bs && (ws.map Word.width == bs.map Binding.width) then
    k (writes bs ws ++ p)
  else reject

private theorem assignM_sound {ds p s bs ws} (hm : Matches ds p s) :
    Witness (assignM ds p bs ws) (fun p' => Matches ds p' (install s bs ws)) := by
  unfold assignM
  cases h : fits ds bs && (ws.map Word.width == bs.map Binding.width) with
  | false => exact Witness.reject
  | true =>
    have ⟨hf,hw⟩ : fits ds bs = true ∧ widthsMatch bs ws := by simpa [widthsMatch] using h
    apply Witness.pure
    exact matches_install hm hf hw

private def instM (ds : List Binding) (p : PartialState) (i : Inst) : Explore PartialState := fun k =>
  readsM ds p i.args fun (args, p') =>
    match evalPure i.op args with
    | some ws => assignM ds p' i.results ws k
    | none => resultsM i.results (fun ws => assignM ds p' i.results ws k)

private def bodyM (ds : List Binding) : List Inst → PartialState → Explore PartialState
  | [], p => fun k => k p
  | i :: is, p => fun k => instM ds p i (fun p' => bodyM ds is p' k)

private theorem bodyM_sound {ds p s t is} (he : ExecBody ds is s t) (hm : Matches ds p s) :
    Witness (bodyM ds is p) (fun p' => Matches ds p' t) := by
  induction he generalizing p with
  | nil => apply Witness.pure; exact hm
  | @cons i is before after args results hread heval hwidth htail ih =>
    apply (readsM_sound hm i.args).bind
    rintro ⟨as,p'⟩ ⟨hr,hp⟩
    have h : args = as := Option.some.inj (hread.symm.trans hr)
    subst as
    rcases heval with h | h
    · simp only [h]
      apply (resultsM_sound hwidth).bind
      intro ws hw
      subst ws
      exact (assignM_sound hp).bind (fun _ hm' => ih hm')
    · simp only [h]
      exact (assignM_sound hp).bind (fun _ hm' => ih hm')

private def claimsM (ds : List Binding) : PartialState → List Claim → Explore (Bool × PartialState)
  | p, [] => fun k => k (true, p)
  | p, c :: cs => fun k => readsM ds p c.operands fun (ws,p') =>
      if c.accepts ws then claimsM ds p' cs k else k (false, p')

private theorem claimsM_sound {ds p s} (hm : Matches ds p s) (cs : List Claim) :
    Witness (claimsM ds p cs) (fun (ok,p') =>
      ok = cs.all (claimHolds ds s) ∧ Matches ds p' s) := by
  induction cs generalizing p with
  | nil => apply Witness.pure; exact ⟨rfl, hm⟩
  | cons c cs ih =>
    apply (readsM_sound hm c.operands).bind
    rintro ⟨ws,p'⟩ ⟨hr,hp⟩
    cases hv : c.accepts ws with
    | false =>
      simp only [hv, Bool.false_eq_true, ite_false]
      apply Witness.pure
      exact ⟨by simp [claimHolds, hr, hv], hp⟩
    | true =>
      simp only [hv, ite_true]
      apply (ih hp).mono
      rintro ⟨ok,p''⟩ ⟨hok, hp'⟩
      exact ⟨by simpa [claimHolds, hr, hv] using hok, hp'⟩

private def invariantM (ds : List Binding) (cert : Certificate) (i : Nat) (p : PartialState) :
    Explore (Bool × PartialState) := fun k =>
  match cert[i]? with
  | none => reject
  | some c => if c.reachable then claimsM ds p c.claims k else k (false,p)

private theorem invariantM_sound {fn cert i p s} (hm : Matches (declarations fn) p s) :
    Witness (invariantM (declarations fn) cert i p) (fun (ok,p') =>
      (ok = true ↔ HoldsAt fn cert i s) ∧ Matches (declarations fn) p' s) := by
  unfold invariantM
  cases hc : cert[i]? with
  | none => exact Witness.reject
  | some c =>
    cases hr : c.reachable with
    | false =>
      simp only [hr, Bool.false_eq_true, ite_false]
      apply Witness.pure
      exact ⟨by simp [HoldsAt, hc, hr], hm⟩
    | true =>
      simp only [hr, ite_true]
      apply (claimsM_sound hm c.claims).mono
      rintro ⟨ok,p'⟩ ⟨hok,hp⟩
      exact ⟨by simp [HoldsAt, hc, hr, hok], hp⟩

private def termM (ds : List Binding) (returns : List Nat) (p : PartialState) :
    Term → Explore (BlockOutcome × PartialState)
  | .jump e => fun k => k (.next e,p)
  | .branchIf cond yes no => fun k => readM ds p cond fun (bit,p') =>
      if bit.width = 1 then k (.next (if bit.bits.toNat = 1 then yes else no),p') else reject
  | .ret vs => fun k => readsM ds p vs fun (xs,p') =>
      if xs.map Word.width = returns then k (.returned xs,p') else reject
  | .indirectJump .. | .call .. | .trapExit .. => fun _ => reject

private theorem termM_sound {ds returns p s} (hm : Matches ds p s) (t : Term) :
    Witness (termM ds returns p t) (fun (o,p') =>
      runTerm ds returns s t = some o ∧ Matches ds p' s) := by
  cases t with
  | jump e => apply Witness.pure; exact ⟨rfl, hm⟩
  | branchIf cond yes no =>
    apply (readM_sound hm cond).bind
    rintro ⟨bit,p'⟩ ⟨hr,hp⟩
    by_cases hw : bit.width = 1
    · simp only [hw, ite_true]
      apply Witness.pure
      exact ⟨by simp [runTerm, hr, hw], hp⟩
    · simp only [hw, ite_false]; exact Witness.reject
  | ret vs =>
    apply (readsM_sound hm vs).bind
    rintro ⟨xs,p'⟩ ⟨hr,hp⟩
    by_cases hw : xs.map Word.width = returns
    · simp only [hw, ite_true]
      apply Witness.pure
      exact ⟨by simp [runTerm, hr, hw], hp⟩
    · simp only [hw, ite_false]; exact Witness.reject
  | indirectJump | call | trapExit => exact Witness.reject

private def edgeM (fn : Function) (p : PartialState) (e : Edge) : Explore PartialState := fun k =>
  match fn.blocks[e.block]? with
  | none => reject
  | some b => readsM (declarations fn) p e.args (fun (xs,p') =>
      assignM (declarations fn) p' b.params xs k)

private theorem edgeM_sound {fn e dst p s xs} (hm : Matches (declarations fn) p s)
    (hb : fn.blocks[e.block]? = some dst) (hr : readOperands (declarations fn) s e.args = some xs) :
    Witness (edgeM fn p e) (fun p' => Matches (declarations fn) p' (install s dst.params xs)) := by
  unfold edgeM
  rw [hb]
  apply (readsM_sound hm e.args).bind
  rintro ⟨ys,p'⟩ ⟨hy,hp⟩
  have he : xs = ys := Option.some.inj (hr.symm.trans hy)
  subst ys
  exact assignM_sound hp

private def arrive (fn : Function) (cert : Certificate) (i : Nat) (p : PartialState) : Check :=
  match fn.blocks[i]? with
  | none => reject
  | some b => bodyM (declarations fn) b.insts p fun p' =>
      invariantM (declarations fn) cert i p' fun (ok,_) => if ok then done else reject

private theorem arrive_sound {fn cert i p s t b gas rest} (hm : Matches (declarations fn) p s)
    (hb : fn.blocks[i]? = some b) (he : ExecBody (declarations fn) b.insts s t)
    (h : arrive fn cert i p gas = some rest) : HoldsAt fn cert i t := by
  simp only [arrive, hb] at h
  obtain ⟨p', _, _, hp, hc⟩ := (bodyM_sound he hm).run h
  obtain ⟨⟨ok,_⟩, _, _, ⟨ho,_⟩, hcheck⟩ := (invariantM_sound hp).run hc
  cases ok with
  | false => contradiction
  | true => exact ho.mp rfl

-- A segment follows only increasing block indices. On a backward edge, check
-- the destination terminator and stop: its separate seed handles continuation.
-- A seed replays its block from independent unknowns and considers only those
-- exits satisfying the claimed terminator invariant. This preserves local
-- instruction/guard correlations rather than guessing a branch flag.
private def verifySegment (fn : Function) (cert : Certificate) :
    Nat → Nat → PartialState → Bool → Check
  | 0, _, _, _ => reject
  | n + 1, i, p, seed =>
    match fn.blocks[i]? with
    | none => reject
    | some b => bodyM (declarations fn) b.insts p fun p' =>
        invariantM (declarations fn) cert i p' fun (ok,p'') =>
          if ok then
            termM (declarations fn) fn.returns p'' b.term fun (outcome,p''') =>
              match outcome with
              | .returned _ => done
              | .next e => edgeM fn p''' e fun next =>
                if i < e.block then verifySegment fn cert n e.block next false
                else arrive fn cert e.block next
          else if seed then done else reject

/-- Coverage on every increasing-index path through the segment and at the
    terminator reached by its first backward edge, if any. -/
def SegmentSafe (fn : Function) (cert : Certificate) : Nat → Nat → BlockState → Prop
  | 0, _, _ => False
  | n + 1, i, s => HoldsAt fn cert i s ∧ ∀ j t, BlockStep fn i s j t →
      if i < j then SegmentSafe fn cert n j t else HoldsAt fn cert j t

private theorem verifySegment_sound {fn cert n i p seed s t b gas rest}
    (hm : Matches (declarations fn) p s) (hb : fn.blocks[i]? = some b)
    (he : ExecBody (declarations fn) b.insts s t) (hs : seed = true → HoldsAt fn cert i t)
    (h : verifySegment fn cert n i p seed gas = some rest) : SegmentSafe fn cert n i t := by
  induction n generalizing i p seed s t b gas rest with
  | zero => contradiction
  | succ n ih =>
    simp only [verifySegment, hb] at h
    obtain ⟨p', _, _, hp, hc⟩ := (bodyM_sound he hm).run h
    obtain ⟨⟨ok,p''⟩, _, _, ⟨ho,hp'⟩, hk⟩ := (invariantM_sound hp).run hc
    have ht : ok = true := by
      cases ok with
      | true => rfl
      | false =>
        cases seed with
        | false => contradiction
        | true => exact ho.mpr (hs rfl)
    subst ok
    refine ⟨ho.mp rfl, ?_⟩
    intro j dest hstep
    cases hstep with
    | @edge src dst _ e _ _ xs hsrc hctrl hdst hr _ hbody =>
      have hsub : b = src := Option.some.inj (hb.symm.trans hsrc)
      subst src
      obtain ⟨⟨o,pt⟩, _, _, ⟨hterm,hpt⟩, hout⟩ := (termM_sound hp' b.term).run hk
      have houtcome : o = .next e := Option.some.inj (hterm.symm.trans hctrl)
      subst o
      obtain ⟨pn, g, r, hpn, hnext⟩ := (edgeM_sound hpt hdst hr).run hout
      by_cases hf : i < e.block
      · simp only [hf, ite_true] at hnext ⊢
        exact ih hpn hdst hbody (by intro hfalse; contradiction) hnext
      · simp only [hf, ite_false] at hnext ⊢
        exact arrive_sound hpn hdst hbody hnext

private def directEdges : Term → List Edge
  | .jump e => [e]
  | .branchIf _ yes no => [yes,no]
  | .ret .. | .indirectJump .. | .call .. | .trapExit .. => []

private theorem next_mem {ds returns s t e} (h : runTerm ds returns s t = some (.next e)) :
    e ∈ directEdges t := by
  cases t with
  | jump edge => simpa [runTerm, directEdges, eq_comm] using h
  | branchIf cond yes no =>
    cases hr : readOperand ds s cond with
    | none => simp [runTerm, hr] at h
    | some bit =>
      by_cases hw : bit.width = 1
      · by_cases hv : bit.bits.toNat = 1 <;> simp [runTerm, hr, hw, hv] at h <;>
          simp [directEdges, ← h]
      · simp [runTerm, hr, hw] at h
  | ret vs =>
    cases hr : readOperands ds s vs with
    | none => simp [runTerm, hr] at h
    | some xs => by_cases hw : xs.map Word.width = returns <;> simp [runTerm, hr, hw] at h
  | indirectJump | call | trapExit => contradiction

private def backTargets : Nat → List Block → List Nat
  | _, [] => []
  | i, b :: bs =>
    ((directEdges b.term).filterMap fun e => if e.block ≤ i then some e.block else none) ++
      backTargets (i + 1) bs

private theorem backTargets_mem {bs i b offset e} (hb : bs[i]? = some b)
    (he : e ∈ directEdges b.term) (hle : e.block ≤ offset + i) :
    e.block ∈ backTargets offset bs := by
  induction bs generalizing i offset with
  | nil => simp at hb
  | cons hd bs ih =>
    cases i with
    | zero =>
      have h : hd = b := by simpa using hb
      subst hd
      simp only [backTargets, List.mem_append, List.mem_filterMap]
      exact Or.inl ⟨e, he, by simpa using hle⟩
    | succ i =>
      apply List.mem_append_right
      exact ih (by simpa using hb) (by omega)

private def writesSlot (id : Nat) (bs : List Binding) : Bool := bs.any fun b => b.id == id

private theorem lookupWord_writes_none {id bs ws} (h : writesSlot id bs = false) :
    lookupWord id (writes bs ws) = none := by
  induction bs generalizing ws with
  | nil => rfl
  | cons b bs ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      have ⟨hb, ht⟩ : (b.id == id) = false ∧ writesSlot id bs = false := by
        simpa only [writesSlot, List.any_cons, Bool.or_eq_false_iff] using h
      have hn : b.id ≠ id := by simpa using hb
      simpa [writes, lookupWord, hn] using ih (ws := ws) ht

private theorem exec_preserves {ds is before after id} (he : ExecBody ds is before after)
    (h : (is.any fun i => writesSlot id i.results) = false) : after id = before id := by
  induction he with
  | nil => rfl
  | cons _ _ _ _ ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simpa [install, lookupWord_writes_none h.1] using ih h.2

private theorem fact_range {fn cert i s c f} (hc : cert[i]? = some c)
    (h : HoldsAt fn cert i s) (hf : f ∈ c.facts) :
    ∃ w, readOperand (declarations fn) s (.value f.id) = some w ∧
      w.width = f.width ∧ f.lo ≤ w.bits.toNat ∧ w.bits.toNat ≤ f.hi := by
  have hall : c.claims.all (claimHolds (declarations fn) s) = true := by
    exact (by simpa [HoldsAt, hc, Bool.and_eq_true] using h :
      c.reachable = true ∧ c.claims.all (claimHolds (declarations fn) s) = true).2
  have hm : .scalar f ∈ c.claims := by simp [BlockCert.claims, hf]
  have hs := List.all_eq_true.mp hall _ hm
  cases hr : readOperand (declarations fn) s (.value f.id) with
  | none => simp [claimHolds, Claim.operands, readOperands, hr] at hs
  | some w =>
    have ha : f.accepts w = true := by
      simpa [claimHolds, Claim.operands, Claim.accepts, readOperands, hr] using hs
    simp only [ScalarFact.accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw, _⟩, _⟩, _⟩, _⟩, hlo⟩, hhi⟩, _⟩, _⟩ := ha
    exact ⟨w, rfl, hw, hlo, hhi⟩

-- Only an already established cutpoint certificate can narrow the seed.
-- In particular, do not consult any destination claims when validating that
-- arrival, and do not narrow an entry slot using a value overwritten by its body.
private def seedFacts (b : Block) (c : BlockCert) : List ScalarFact :=
  c.facts.filter fun f => (8 < f.width) && (f.width ≤ 64) && (f.hi - f.lo < 256) &&
    !(b.insts.any fun i => writesSlot f.id i.results)

private def preload : List ScalarFact → PartialState → Explore PartialState
  | [], p => fun k => k p
  | f :: fs, p => fun k => chooseRange f.width f.lo f.hi fun w => preload fs ((f.id,w) :: p) k

private theorem preload_sound {ds s fs p} (hm : Matches ds p s)
    (hr : ∀ f ∈ fs, ∃ w, readOperand ds s (.value f.id) = some w ∧
      w.width = f.width ∧ f.lo ≤ w.bits.toNat ∧ w.bits.toNat ≤ f.hi) :
    Witness (preload fs p) (fun p' => Matches ds p' s) := by
  induction fs generalizing p with
  | nil => apply Witness.pure; exact hm
  | cons f fs ih =>
    obtain ⟨w, hw, hwidth, hlo, hhi⟩ := hr f (List.mem_cons_self ..)
    have hs := chooseRange_sound hlo hhi
    rw [hwidth] at hs
    change Witness (fun k => chooseRange f.width f.lo f.hi (fun w => preload fs ((f.id,w) :: p) k)) _
    apply hs.bind
    intro x hx
    subst x
    exact ih (matches_cons hm hw) (fun g hg => hr g (List.mem_cons_of_mem _ hg))

private def verifySeed (fn : Function) (cert : Certificate) (i : Nat) : Check :=
  match fn.blocks[i]?, cert[i]? with
  | some b, some c =>
    if c.reachable then
      preload (seedFacts b c) [] (fun p => verifySegment fn cert fn.blocks.length i p true)
    else done
  | _, _ => reject

private theorem verifySeed_sound {fn cert i b s t gas rest}
    (hb : fn.blocks[i]? = some b) (he : ExecBody (declarations fn) b.insts s t)
    (ht : HoldsAt fn cert i t) (h : verifySeed fn cert i gas = some rest) :
    SegmentSafe fn cert fn.blocks.length i t := by
  cases hc : cert[i]? with
  | none => simp [HoldsAt, hc] at ht
  | some c =>
    have hreach : c.reachable = true := by
      exact (by simpa [HoldsAt, hc, Bool.and_eq_true] using ht :
        c.reachable = true ∧ c.claims.all (claimHolds (declarations fn) t) = true).1
    have hrange : ∀ f ∈ seedFacts b c, ∃ w,
        readOperand (declarations fn) s (.value f.id) = some w ∧
        w.width = f.width ∧ f.lo ≤ w.bits.toNat ∧ w.bits.toNat ≤ f.hi := by
      intro f hf
      have ⟨hf, hp⟩ := List.mem_filter.mp hf
      have hn : (b.insts.any fun i => writesSlot f.id i.results) = false := by
        have hnot := ((Bool.and_eq_true _ _).mp hp).2
        cases hn : (b.insts.any fun i => writesSlot f.id i.results) with
        | false => rfl
        | true => simp [hn] at hnot
      simpa only [readOperand, exec_preserves he hn] using fact_range hc ht hf
    simp only [verifySeed, hb, hc, hreach, ite_true] at h
    obtain ⟨p, _, _, hm, hnext⟩ := (preload_sound (matches_empty _ _) hrange).run h
    exact verifySegment_sound hm hb he (fun _ => ht) hnext

private def checkSeeds (fn : Function) (cert : Certificate) : List Nat → Check
  | [] => done
  | i :: is => fun budget =>
    (verifySeed fn cert i budget).bind (checkSeeds fn cert is)

private theorem checkSeeds_sound {fn cert indices i gas rest}
    (hi : i ∈ indices) (h : checkSeeds fn cert indices gas = some rest) :
    ∃ g r, verifySeed fn cert i g = some r := by
  induction indices generalizing gas with
  | nil => contradiction
  | cons j js ih =>
    simp only [List.mem_cons] at hi
    cases hj : verifySeed fn cert j gas with
    | none => simp [checkSeeds, hj] at h
    | some left =>
      rcases hi with hi | hi
      · subst j
        exact ⟨gas, left, hj⟩
      · exact ih hi (by simpa [checkSeeds, hj] using h)

private def supportedTerm : Term → Bool
  | .jump .. | .branchIf .. | .ret .. => true
  | .indirectJump .. | .call .. | .trapExit .. => false

/-- Targets of all non-increasing CFG edges, independent of feasibility. -/
def seedIndices (fn : Function) : List Nat := (backTargets 0 fn.blocks).eraseDups

private def checkRuns (fn : Function) (cert : Certificate) : Option Nat := do
  let left ← verifySegment fn cert fn.blocks.length 0 [] false 32768
  checkSeeds fn cert (seedIndices fn) left

/-- Rejection may indicate a false claim or a resource limit. A fresh word
    requires at most 256 candidates: from its full width or from an already
    established cutpoint range. Computed words may be wider. A shared budget
    caps candidate instantiations across cuts; no loop is unrolled. -/
def checkCertificate (fn : Function) (cert : Certificate) : Bool :=
  (fn.blocks.length == cert.length) &&
  (fn.blocks[0]?.any fun b => b.params.isEmpty) &&
  (fn.blocks.all fun b => supportedTerm b.term) &&
  (checkRuns fn cert).isSome

/-- Unbounded-width proof interface for the same cutpoints. These obligations
    can also be proved symbolically, without the enumerator's resource limits. -/
def CutpointObligations (fn : Function) (cert : Certificate) : Prop :=
  (∀ b s t, fn.blocks[0]? = some b → ExecBody (declarations fn) b.insts s t →
    SegmentSafe fn cert fn.blocks.length 0 t) ∧
  (∀ i ∈ seedIndices fn, ∀ b s t, fn.blocks[i]? = some b →
    ExecBody (declarations fn) b.insts s t → HoldsAt fn cert i t →
    SegmentSafe fn cert fn.blocks.length i t)

theorem cutpointObligations_sound {fn cert} (h : CutpointObligations fn cert) : Covers fn cert := by
  intro i s hreach
  suffices hs : ∃ n, SegmentSafe fn cert n i s by
    obtain ⟨n, hn⟩ := hs
    cases n with
    | zero => contradiction
    | succ n => exact hn.1
  induction hreach with
  | entry hb _ he =>
    exact ⟨fn.blocks.length, h.1 _ _ _ hb he⟩
  | @step i j before after _ hstep ih =>
    obtain ⟨n, hs⟩ := ih
    cases n with
    | zero => contradiction
    | succ n =>
      have hn := hs.2 j after hstep
      by_cases hf : i < j
      · exact ⟨n, by simpa only [hf, ite_true] using hn⟩
      · have hcovered : HoldsAt fn cert j after := by simpa only [hf, ite_false] using hn
        cases hstep with
        | @edge src dst _ e _ _ _ hsrc hctrl hdst _ _ he =>
          have ht : e.block ∈ seedIndices fn := by
            exact List.mem_eraseDups.mpr (backTargets_mem hsrc (next_mem hctrl) (by omega))
          exact ⟨fn.blocks.length, h.2 _ ht _ _ _ hdst he hcovered⟩

theorem checkCertificate_obligations {fn cert} (h : checkCertificate fn cert = true) :
    CutpointObligations fn cert := by
  have hrun : (checkRuns fn cert).isSome = true := by simp [checkCertificate] at h; exact h.2
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hrun
  cases he : verifySegment fn cert fn.blocks.length 0 [] false 32768 with
  | none => simp [checkRuns, he] at hr
  | some left =>
    have hseeds : checkSeeds fn cert (seedIndices fn) left = some r := by
      simpa [checkRuns, he] using hr
    constructor
    · intro b s t hb hbody
      exact verifySegment_sound (matches_empty _ _) hb hbody (by simp) he
    · intro i hi b s t hb hbody hc
      obtain ⟨_, _, hs⟩ := checkSeeds_sound hi hseeds
      exact verifySeed_sound hb hbody hc hs

/-- Kernel-checked soundness for all width-exact input tuples and every reachable
    terminator, including arbitrarily many traversals of back edges. -/
theorem checkCertificate_sound {fn : Function} {cert : Certificate} :
    checkCertificate fn cert = true → Covers fn cert :=
  fun h => cutpointObligations_sound (checkCertificate_obligations h)

end CustomIR
