-- Each mask certifies the value at its set bits. The guards below mirror
-- the host's mask coverage tests, not the equalities being proved.
def KnownZero {w : Nat} (x mask : BitVec w) : Prop := x &&& mask = 0

def KnownOne {w : Nat} (x mask : BitVec w) : Prop := ~~~x &&& mask = 0

def FactZero {w : Nat} (b : BitVec w) : Prop :=
  KnownZero b (BitVec.allOnes w)

def FactAndIdentity {w : Nat} (a b : BitVec w) : Prop :=
  ∃ za ob, KnownZero a za ∧ KnownOne b ob ∧ za ||| ob = BitVec.allOnes w

def FactOrIdentity {w : Nat} (a b : BitVec w) : Prop :=
  ∃ oa zb, KnownOne a oa ∧ KnownZero b zb ∧ oa ||| zb = BitVec.allOnes w

def FactDisjoint {w : Nat} (a b : BitVec w) : Prop :=
  ∃ za zb, KnownZero a za ∧ KnownZero b zb ∧ za ||| zb = BitVec.allOnes w

def FactZeroExt {w : Nat} (k : Nat) (a : BitVec w) : Prop :=
  KnownZero a (BitVec.allOnes w <<< k)

def FactSignExt {w : Nat} (k : Nat) (a : BitVec w) : Prop :=
  KnownZero a (BitVec.allOnes w <<< (k - 1)) ∨
    KnownOne a (BitVec.allOnes w <<< (k - 1))
