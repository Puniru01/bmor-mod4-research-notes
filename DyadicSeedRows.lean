import DyadicSeed
import DyadicSeedNumbers

open BmorModFour.Quotient

namespace BmorModFour.MomentSeed

theorem seedOne_of_rows (h : correctRows 1 8000000000 seedOne) :
    |psi 1 8000000000 - 4000000000| ≤ 200000 :=
  seed_of_checked_box (by decide) _ h ((by decide : (3999806000 : ℚ) ≤ 3999806209).trans boxOne_bounds.1)
    (boxOne_bounds.2.trans (by decide))

theorem seedThree_of_rows (h : correctRows 3 8000000000 seedThree) :
    |psi 3 8000000000 - 4000000000| ≤ 200000 :=
  seed_of_checked_box (by decide) _ h ((by decide : (3999806000 : ℚ) ≤ 3999898379).trans boxThree_bounds.1)
    (boxThree_bounds.2.trans (by decide))

theorem seed_coprime_of_rows (a : ℕ) (ha : a.Coprime 4)
    (h₁ : correctRows 1 8000000000 seedOne) (h₃ : correctRows 3 8000000000 seedThree) :
    |psi a 8000000000 - 4000000000| ≤ 200000 := by
  have g : (a%4).gcd 4 = 1 := (Nat.gcd_rec 4 a).symm.trans ha.symm
  have hlt := Nat.mod_lt a (by decide : 0 < 4)
  have h0 : a%4 ≠ 0 := by intro h; rw [h] at g; exact (by decide : Nat.gcd 0 4 ≠ 1) g
  have h2 : a%4 ≠ 2 := by intro h; rw [h] at g; exact (by decide : Nat.gcd 2 4 ≠ 1) g
  rcases (show a%4 = 1 ∨ a%4 = 3 by omega) with h | h
  · simpa only [psi, residues, h, Nat.reduceMod] using seedOne_of_rows h₁
  · simpa only [psi, residues, h, Nat.reduceMod] using seedThree_of_rows h₃

#print axioms seedOne_of_rows
#print axioms seedThree_of_rows
#print axioms seed_coprime_of_rows

end BmorModFour.MomentSeed
