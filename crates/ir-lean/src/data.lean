import Init.Data.BitVec.Basic
import Init.Omega

/- Syntax data only. Block IDs are zero-based indices into `Function.blocks`.
   Widths are in bits, except that `Access.align` is in bytes. -/
namespace CustomIR

structure Binding where
  id : Nat
  width : Nat
  deriving Repr

inductive Operand where
  | value (id : Nat)
  | imm {width : Nat} (bits : BitVec width)
  deriving Repr

inductive Unary where
  | not | neg | clz | ctz | popcnt
  deriving Repr

inductive Binary where
  | add | sub | mul | udiv | sdiv | urem | srem
  | and | or | xor | shl | lshr | ashr | rol | ror
  | eq | ne | ult | ule | slt | sle
  deriving Repr

inductive Endian where
  | little | big
  deriving Repr

structure Access where
  width : Nat
  endian : Endian
  align : Nat
  deriving Repr

inductive TrapReason where
  | unimplemented | fpSubnormal | fpRoundingMode | fpControlState
  | arch (code : Nat)
  deriving DecidableEq, Repr

inductive BarrierReason where
  | fence
  | arch (code : Nat)
  deriving Repr

/-- Syntactic event descriptors; operands and result bindings belong to the instruction. -/
inductive Event where
  | readReg (reg width : Nat)
  | writeReg (reg width : Nat)
  | readMem (access : Access)
  | writeMem (access : Access)
  | readInput (id width : Nat)
  | trap (reason : TrapReason)
  | barrier (reason : BarrierReason)
  | deviceRead (device width : Nat)
  | deviceWrite (device width : Nat)
  deriving Repr

inductive FpFormat where
  | f32 | f64
  deriving Repr

inductive NanPolicy where
  | first | firstNegative | canonical
  deriving Repr

inductive Tininess where
  | before | after
  deriving Repr

structure FpPolicy where
  daz : Bool
  ftz : Bool
  nan : NanPolicy
  tininess : Tininess
  trapSubnormal : Bool
  deriving Repr

inductive FpKind where
  | add | sub | mul | div | sqrt | fma | eq | lt | le | unordered
  | toInt (width : Nat) (signed : Bool)
  | fromInt (width : Nat) (signed : Bool)
  | convert (dst : FpFormat)
  deriving Repr

structure FpInst where
  kind : FpKind
  format : FpFormat
  policy : FpPolicy
  deriving Repr

inductive Op where
  | const {width : Nat} (bits : BitVec width)
  | unary (op : Unary)
  | binary (op : Binary)
  | adc | sbb | select
  | extract (lo width : Nat)
  | concat
  | zext (width : Nat)
  | sext (width : Nat)
  | trunc (width : Nat)
  | laneMap (lane : Nat) (op : Binary)
  | byteSelect
  | fp (inst : FpInst)
  | event (event : Event)
  deriving Repr

structure Inst where
  results : List Binding
  op : Op
  args : List Operand
  deriving Repr

structure Edge where
  block : Nat
  args : List Operand
  deriving Repr

inductive Term where
  | jump (edge : Edge)
  | branchIf (cond : Operand) (yes no : Edge)
  | indirectJump (context target : Operand)
  | call (context target : Operand) (continuation : Edge)
  | ret (values : List Operand)
  | trapExit (reason : TrapReason)
  deriving Repr

structure Block where
  params : List Binding
  insts : List Inst
  term : Term
  deriving Repr

structure Function where
  name : String
  params : List Binding
  returns : List Nat
  blocks : List Block
  deriving Repr
