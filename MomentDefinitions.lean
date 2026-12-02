import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace BmorModFour.Moments

def primeMoment (n a k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n+1), if Nat.mod i 4 = a ∧ i.Prime then i^k else 0

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def primeQuad (n a : ℕ) : Quad :=
  (primeMoment n a 0, primeMoment n a 1, primeMoment n a 2, primeMoment n a 3)

end BmorModFour.Moments
