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

end CustomIR
