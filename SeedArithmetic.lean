import Init.Data.Rat.Basic

namespace BmorModFour.MomentSeed

abbrev Row := Nat × Nat × Nat × Nat

def logTermData (a b i : Nat) : Nat :=
  (2 * 2^48 * (a-b)^(2*i+1)) / ((2*i+1) * (a+b)^(2*i+1))

def logSumData (a b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => logSumData a b k + logTermData a b k

/-- The same 16-term rational logarithm endpoints used by LogSumOracle.
The equality with its analytic implementation is proved in MomentShell. -/
def seedLogQ (n : Nat) : Rat × Rat :=
  let e := n.log2
  let b := 2^e
  let lower := logSumData n b 16
  let lo := e * 195103586505159 + lower
  ((lo : Rat) / 281474976710656, ((lo + 17*(e+1) : Nat) : Rat) / 281474976710656)

def subRow (u l : Row) : Row :=
  (u.1-l.1, u.2.1-l.2.1, u.2.2.1-l.2.2.1, u.2.2.2-l.2.2.2)

def central (c : Nat) (r : Row) : Rat × Rat × Rat :=
  let k : Rat := 2/c
  (k*r.2.1-r.1, k^2*r.2.2.1-2*k*r.2.1+r.1,
   k^3*r.2.2.2-3*k^2*r.2.2.1+3*k*r.2.1-r.1)

/-- Rational endpoints for a whole shell, with the variance correction.
Division by a zero count gives zero in the empty shell. -/
def box (c : Nat) (r : Row) : Rat × Rat :=
  let m := central c r
  let logC := seedLogQ c
  let logTwo := seedLogQ 2
  (r.1*(logC.1-logTwo.2) + (m.1-17*m.2.1/32+43*m.2.2/120),
   r.1*(logC.2-logTwo.1) + (m.1-m.2.1/2+m.2.2/3-3/16*m.2.1^2/r.1))

def zeroRow : Row := (0,0,0,0)

def dyadicBox : Nat → List Row → Rat × Rat
  | _, [] => (0,0)
  | x, r :: rs =>
      let l := x/2
      let b := box (l+x+1) (subRow r (rs.headD zeroRow))
      let prior := dyadicBox l rs
      (b.1+prior.1, b.2+prior.2)

end BmorModFour.MomentSeed
