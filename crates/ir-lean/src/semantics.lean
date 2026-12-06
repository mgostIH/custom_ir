namespace CustomIR

/-- A concrete IR value with its bit width. -/
structure Word where
  width : Nat
  bits : BitVec width
  deriving DecidableEq, Repr

def Word.ofNat (width value : Nat) : Word := ⟨width, BitVec.ofNat width value⟩

def Word.ofInt (width : Nat) (value : Int) : Word := ⟨width, BitVec.ofInt width value⟩

private def validWidth (width : Nat) : Bool := decide (0 < width ∧ width ≤ 65535)

private def flag (value : Bool) : Word := ⟨1, BitVec.ofBool value⟩

private def evalUnary (op : Unary) (x : BitVec w) : BitVec w :=
  match op with
  | .not => ~~~x
  | .neg => -x
  | .clz => BitVec.ofNat w (if x.toNat == 0 then w else w - (x.toNat.log2 + 1))
  | .ctz =>
    let n := x.toNat
    -- For n ≠ 0, n XOR (n-1) has its highest bit at n's lowest set bit.
    BitVec.ofNat w (if n == 0 then w else (n ^^^ (n - 1)).log2)
  | .popcnt => x.cpop

private def isComparison : Binary → Bool
  | .eq | .ne | .ult | .ule | .slt | .sle => true
  | .add | .sub | .mul | .udiv | .sdiv | .urem | .srem | .and | .or | .xor
  | .shl | .lshr | .ashr | .rol | .ror => false

private def evalBinary (op : Binary) (a b : BitVec w) : Word :=
  match op with
  | .add => ⟨w, a + b⟩
  | .sub => ⟨w, a - b⟩
  | .mul => ⟨w, a * b⟩
  -- SMT-LIB division by zero: all ones except for a negative signed dividend.
  -- Remainder by zero returns the dividend. Signed operations round toward zero,
  -- and min / -1 wraps at the operand width.
  | .udiv => ⟨w, a.smtUDiv b⟩
  | .sdiv => ⟨w, a.smtSDiv b⟩
  | .urem => ⟨w, a % b⟩
  | .srem => ⟨w, a.srem b⟩
  | .and => ⟨w, a &&& b⟩
  | .or => ⟨w, a ||| b⟩
  | .xor => ⟨w, a ^^^ b⟩
  -- Interpret the full bit pattern of the count as unsigned. Do not construct
  -- a potentially enormous intermediate when a shift is outside the width.
  | .shl => ⟨w, if b.toNat < w then a <<< b.toNat else 0⟩
  | .lshr => ⟨w, if b.toNat < w then a >>> b.toNat else 0⟩
  | .ashr => ⟨w, a.sshiftRight (min b.toNat (w - 1))⟩
  | .rol => ⟨w, a.rotateLeft b.toNat⟩
  | .ror => ⟨w, a.rotateRight b.toNat⟩
  | .eq => flag (a == b)
  | .ne => flag (a != b)
  | .ult => flag (a.ult b)
  | .ule => flag (a.ule b)
  | .slt => flag (a.slt b)
  | .sle => flag (a.sle b)

private def evalCarry (subtract : Bool) (a b : BitVec w) (input : BitVec 1) : List Word :=
  let c := input.setWidth w
  let result := if subtract then a - b - c else a + b + c
  let carry := if subtract then a.toNat < b.toNat + input.toNat
               else 2 ^ w ≤ a.toNat + b.toNat + input.toNat
  let overflow := ((a.msb != b.msb) == subtract) && (result.msb != a.msb)
  [⟨w, result⟩, flag carry, flag overflow]

private def evalLaneMap (lane : Nat) (op : Binary) (a b : BitVec w) : Word :=
  Word.ofNat w <| (w / lane).fold (fun i _ result =>
    let offset := i * lane
    let x := a.extractLsb' offset lane
    let y := b.extractLsb' offset lane
    result ||| ((evalBinary op x y).bits.toNat <<< offset)) 0

private def evalByteSelect (source indices : BitVec w) : Word :=
  Word.ofNat w <| (w / 8).fold (fun i _ result =>
    let offset := 8 * i
    let index := (indices.extractLsb' offset 8).toNat
    -- Reading above the source's width yields zero, not wrapping the index.
    let byte := source.extractLsb' (8 * index) 8
    result ||| (byte.toNat <<< offset)) 0

/-- Evaluate a deterministic integer operation, returning results in binding order.
`none` means the operands do not meet the verifier's shape rules or the
operation is outside this model. Floating point (which can fault) and
architectural events require separate semantics; `none` is not a transition,
no-op, or trap for either. -/
def evalPure (op : Op) (args : List Word) : Option (List Word) :=
  if !args.all (fun a => validWidth a.width) then none else
  match op, args with
  | .const (width := w) bits, [] => if validWidth w then some [⟨w, bits⟩] else none
  | .unary op, [a] => some [⟨a.width, evalUnary op a.bits⟩]
  | .binary op, [a, b] =>
    if h : b.width = a.width then some [evalBinary op a.bits (b.bits.cast h)] else none
  | .adc, [a, b, input] | .sbb, [a, b, input] =>
    if h : b.width = a.width then
      if h' : input.width = 1 then
        let subtract := match op with | .sbb => true | _ => false
        some (evalCarry subtract a.bits (b.bits.cast h) (input.bits.cast h'))
      else none
    else none
  | .select, [cond, yes, no] =>
    if cond.width == 1 && yes.width == no.width then
      some [if cond.bits.toNat != 0 then yes else no]
    else none
  | .extract lo w, [a] =>
    if validWidth w && lo + w ≤ a.width then some [⟨w, a.bits.extractLsb' lo w⟩] else none
  | .concat, [hi, lo] =>
    let w := hi.width + lo.width
    if validWidth w then some [⟨w, hi.bits ++ lo.bits⟩] else none
  | .zext w, [a] =>
    if validWidth w && a.width ≤ w then some [⟨w, a.bits.zeroExtend w⟩] else none
  | .sext w, [a] =>
    if validWidth w && a.width ≤ w then some [⟨w, a.bits.signExtend w⟩] else none
  | .trunc w, [a] =>
    if validWidth w && w ≤ a.width then some [⟨w, a.bits.truncate w⟩] else none
  | .laneMap lane op, [a, b] =>
    if h : b.width = a.width then
      if validWidth lane && !isComparison op && a.width % lane == 0 then
        some [evalLaneMap lane op a.bits (b.bits.cast h)]
      else none
    else none
  | .byteSelect, [source, indices] =>
    if h : indices.width = source.width then
      if source.width % 8 == 0 then
        some [evalByteSelect source.bits (indices.bits.cast h)]
      else none
    else none
  | .fp _, _ | .event _, _ => none
  | _, _ => none

/-! ## Function-level operational semantics

A fuel-bounded concrete interpreter for verified functions over the integer
operations above, block parameters, branches, register cells, byte memory, the
host's input stream and its trap notifications. It is the Lean oracle of the
differential IR fuzzer. Registers and memory are association lists: every
accessed register and byte must already exist, as in the bounded replay host.
`none` means a fault, an operation outside this model (floating point, device
and barrier events), or exhausted fuel; it is never a successful run. Fuel counts
entered blocks. A `call` suspends the run at its target; `runSegment` also
returns the state that resumes at its continuation. -/

/-- Disjoint memory regions: a base address and its byte values. -/
abbrev Memory := List (Nat × List Nat)
/-- Register or SSA cells by numeric ID. -/
abbrev Cells := List (Nat × Word)
/-- The host's input stream: the word for the `n`th `read_input` of a run
    (counting every source), by source ID and width. -/
abbrev InputStream := Nat → Nat → Nat → Word

inductive Exit where
  | ret (values : List Word)
  | indirectJump (context target : Nat)
  | call (context target : Nat)
  | trap (reason : TrapReason)
  deriving DecidableEq, Repr

/-- The exit and the host-visible state: registers, memory and every trap
    notification so far, oldest first. -/
structure Final where
  exit : Exit
  regs : Cells
  memory : Memory
  traps : List TrapReason
  deriving DecidableEq, Repr

structure State where
  values : Cells
  regs : Cells
  memory : Memory
  /-- How many `read_input` events the host has answered. -/
  consumed : Nat
  traps : List TrapReason

private def lookup (cells : Cells) (key : Nat) : Option Word :=
  (cells.find? (·.1 == key)).map (·.2)

private def operand (values : Cells) : Operand → Option Word
  | .value id => lookup values id
  | .imm (width := w) bits => some ⟨w, bits⟩

/-- Bind results or block parameters newest first, so loop-carried rebinding shadows. -/
private def bindAll (values : Cells) (bindings : List Binding) (words : List Word) :
    Option Cells :=
  if bindings.length = words.length ∧ (bindings.zip words).all (fun p => p.1.width == p.2.width)
  then some ((bindings.zip words).map (fun p => (p.1.id, p.2)) ++ values)
  else none

/-- Whole-byte width and the IR alignment precondition, checked before mapping. -/
private def accessSize (a : Access) (address : Nat) : Option Nat :=
  if a.width % 8 = 0 ∧ 0 < a.width ∧ 0 < a.align ∧ address % a.align = 0
  then some (a.width / 8) else none

/-- The region containing every accessed byte, and the offset of the first. -/
private def locate (memory : Memory) (address size : Nat) : Option (Nat × List Nat × Nat) :=
  if address + size > 2 ^ 64 then none else
    memory.findSome? fun r =>
      if r.1 ≤ address ∧ address + size ≤ r.1 + r.2.length
      then some (r.1, r.2, address - r.1) else none

private def loadBytes (endian : Endian) (bytes : List Nat) : Nat :=
  match endian with
  | .little => bytes.foldr (fun b acc => b + 256 * acc) 0
  | .big => bytes.foldl (fun acc b => 256 * acc + b) 0

private def storeBytes (endian : Endian) (value size : Nat) : List Nat :=
  let little := (List.range size).map fun i => value / 256 ^ i % 256
  match endian with
  | .little => little
  | .big => little.reverse

private def readMem (memory : Memory) (a : Access) (address : Nat) : Option Word := do
  let size ← accessSize a address
  let (_, bytes, offset) ← locate memory address size
  pure (Word.ofNat a.width (loadBytes a.endian ((bytes.drop offset).take size)))

private def writeMem (memory : Memory) (a : Access) (address : Nat) (value : Word) :
    Option Memory := do
  let size ← accessSize a address
  guard (value.width = a.width)
  let (base, bytes, offset) ← locate memory address size
  let updated := bytes.take offset ++ storeBytes a.endian value.bits.toNat size
    ++ bytes.drop (offset + size)
  pure (memory.map fun r => if r.1 = base then (base, updated) else r)

/-- Host addresses and control targets are the low 64 bits of their operand. -/
private def low64 (word : Word) : Nat := word.bits.toNat % 2 ^ 64

/-- A host trap notification is recorded and execution continues. -/
private def event (input : InputStream) (st : State) : Event → List Word → Option (List Word × State)
  | .readReg reg w, [] => do
    let v ← lookup st.regs reg
    guard (v.width = w)
    pure ([v], st)
  | .writeReg reg w, [v] => do
    guard (v.width = w ∧ st.regs.any (·.1 == reg) = true)
    pure ([], { st with regs := st.regs.map (fun p => if p.1 = reg then (reg, v) else p) })
  | .readMem a, [address] => do
    let v ← readMem st.memory a (low64 address)
    pure ([v], st)
  | .writeMem a, [address, v] => do
    let memory ← writeMem st.memory a (low64 address) v
    pure ([], { st with memory })
  | .readInput source w, [] => do
    let v := input st.consumed source w
    guard (v.width = w)
    pure ([v], { st with consumed := st.consumed + 1 })
  | .trap reason, [] => pure ([], { st with traps := st.traps ++ [reason] })
  | _, _ => none

private def stepInst (input : InputStream) (st : State) (inst : Inst) : Option State := do
  let args ← inst.args.mapM (operand st.values)
  let (results, next) ← match inst.op with
    | .event e => event input st e args
    | op => (evalPure op args).map fun words => (words, st)
  let values ← bindAll st.values inst.results results
  pure { next with values }

/-- Assign an edge's arguments in the source environment, then bind the target's parameters. -/
private def enter (f : Function) (st : State) (edge : Edge) : Option State := do
  let words ← edge.args.mapM (operand st.values)
  let target ← f.blocks[edge.block]?
  let values ← bindAll st.values target.params words
  pure { st with values }

private def address (st : State) (context target : Operand) : Option (Nat × Nat) := do
  let c ← operand st.values context
  let t ← operand st.values target
  pure (c.bits.toNat % 2 ^ 32, low64 t)

private def final (st : State) (exit : Exit) : Final := ⟨exit, st.regs, st.memory, st.traps⟩

/-- One run to an exit. A `call` also yields the state entering its continuation
    (edge arguments bound in the caller's environment) and that block's index;
    a host resumes there after any register changes of its own. -/
structure Segment where
  final : Final
  resume : Option (State × Nat)

def runSegment (f : Function) (input : InputStream) : Nat → State → Nat → Option Segment
  | 0, _, _ => none
  | fuel + 1, st, index => do
    let block ← f.blocks[index]?
    let st ← block.insts.foldlM (stepInst input) st
    match block.term with
    | .jump edge => runSegment f input fuel (← enter f st edge) edge.block
    | .branchIf cond yes no =>
      let c ← operand st.values cond
      let edge := if c.bits.toNat = 0 then no else yes
      runSegment f input fuel (← enter f st edge) edge.block
    | .ret values => pure ⟨final st (.ret (← values.mapM (operand st.values))), none⟩
    | .indirectJump context target =>
      let (c, t) ← address st context target
      pure ⟨final st (.indirectJump c t), none⟩
    | .call context target continuation =>
      let (c, t) ← address st context target
      pure ⟨final st (.call c t), some (← enter f st continuation, continuation.block)⟩
    | .trapExit reason => pure ⟨final st (.trap reason), none⟩

/-- The state entering `f`'s entry block on `args`, with an unread input stream. -/
def entryState (f : Function) (args : List Word) (regs : Cells) (memory : Memory) : Option State := do
  let values ← bindAll [] f.params args
  pure { values, regs, memory, consumed := 0, traps := [] }

/-- Run `f` from its entry block to its first exit. -/
def runFunction (f : Function) (input : InputStream) (fuel : Nat) (args : List Word) (regs : Cells)
    (memory : Memory) : Option Final := do
  let segment ← runSegment f input fuel (← entryState f args regs memory) 0
  pure segment.final

end CustomIR
