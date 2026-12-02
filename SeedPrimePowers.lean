import QuotientIdentity
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators
open BmorModFour.Quotient

namespace BmorModFour.MomentSeed

def lanePrimes (a n : ℕ) := (residues a n).filter Nat.Prime

noncomputable def theta (a n : ℕ) : ℝ := ∑ p ∈ lanePrimes a n, Real.log p

/-- Projecting the proper prime powers onto a lane only removes nonnegative terms. -/
theorem proper_power_sandwich (a n : ℕ) :
    0 ≤ psi a n - theta a n ∧
    psi a n - theta a n ≤ Chebyshev.psi n - Chebyshev.theta n := by
  let rem := fun k : ℕ => ArithmeticFunction.vonMangoldt k - if k.Prime then Real.log (k : ℝ) else 0
  have pos (k : ℕ) : 0 ≤ rem k := by
    by_cases hp : k.Prime
    · simp [rem, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simpa [rem, hp] using (ArithmeticFunction.vonMangoldt_nonneg (n:=k))
  have localSum : psi a n - theta a n = ∑ k ∈ residues a n, rem k := by
    unfold psi theta lanePrimes
    rw [Finset.sum_filter, Finset.sum_sub_distrib]
  have globalSum : Chebyshev.psi n - Chebyshev.theta n = ∑ k ∈ Finset.range (n+1), rem k := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
      ← Nat.range_succ_eq_Icc_zero, Finset.sum_filter, Finset.sum_sub_distrib]
  rw [localSum, globalSum]
  exact ⟨Finset.sum_nonneg fun i _ => pos i,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => pos i)⟩

private theorem coarse_psi (m b e l : ℕ) (hm : 1 ≤ m) (hs : m ≤ b^2)
    (he : m ≤ 2^e) (hl : 694*e ≤ 1000*l) :
    Chebyshev.psi m ≤ (139/100 : ℝ)*m + 2*b*l := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have log2 : Real.log 2 ≤ 694/1000 := by linarith only [Real.log_two_lt_d9]
  have log4 : Real.log 4 ≤ 139/100 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [log2]
  have rt : Real.sqrt m ≤ b := Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hs⟩
  have lg := Real.log_le_log (by linarith : 0 < (m : ℝ)) (by exact_mod_cast he : (m : ℝ) ≤ (2:ℝ)^e)
  rw [Real.log_pow] at lg
  have radix := mul_le_mul_of_nonneg_left log2 (by positivity : 0 ≤ (e:ℝ))
  have cap : (694:ℝ)*e ≤ 1000*l := by exact_mod_cast hl
  have logm : Real.log (m:ℝ) ≤ l := by linarith only [lg,radix,cap]
  have hlpos := Real.log_nonneg hm1
  calc
    _ ≤ Real.log 4*m + 2*Real.sqrt m*Real.log m := Chebyshev.psi_le hm1
    _ ≤ _ := by gcongr

/-- A bound at the actual seed, taken wholly from Mathlib's Chebyshev estimates. -/
theorem seed_proper_powers (a : ℕ) :
    theta a 8000000000 ≤ psi a 8000000000 ∧
    psi a 8000000000 ≤ theta a 8000000000 + 135265 := by
  have s := proper_power_sandwich a 8000000000
  have cp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi 8000000000
  have r2 : (8000000000:ℝ) ^ (2:ℝ)⁻¹ ≤ 89443 :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  have r3 : (8000000000:ℝ) ^ (3:ℝ)⁻¹ ≤ 2000 :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  have r5 : (8000000000:ℝ) ^ (5:ℝ)⁻¹ ≤ 100 :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  have b2 := (Chebyshev.psi_mono r2).trans (coarse_psi 89443 300 17 12 (by decide) (by decide) (by decide) (by decide))
  have b3 := (Chebyshev.psi_mono r3).trans (coarse_psi 2000 45 11 8 (by decide) (by decide) (by decide) (by decide))
  have b5 := (Chebyshev.psi_mono r5).trans (coarse_psi 100 10 7 5 (by decide) (by decide) (by decide) (by decide))
  norm_num only [Nat.cast_ofNat] at s b2 b3 b5
  exact ⟨by linarith only [s.1], by linarith only [s.2,cp,b2,b3,b5]⟩

end BmorModFour.MomentSeed
