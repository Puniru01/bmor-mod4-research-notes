import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace BmorModFour.LogOracle

/-
The 16-term rational logarithm bound through scaledLogInterval below is
from the project's checked Task51ebe2106a7ce7d12ca5fbcf, lines 367–458.
We evaluate the full mantissa ratio for the present anchors.
-/
private def logScale : ℕ := 2 ^ 48

private def logTerm (a b i : ℕ) : ℕ :=
  (2 * logScale * (a - b) ^ (2 * i + 1)) / ((2 * i + 1) * (a + b) ^ (2 * i + 1))

private def logLower (a b : ℕ) : ℕ := ∑ i ∈ Finset.range 16, logTerm a b i

private theorem castDivBounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧
      (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hbR).2
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_le_iff₀ hbR).2
    have h : a ≤ (a / b + 1) * b := by
      have h₁ := Nat.div_add_mod a b
      have h₂ := Nat.mod_lt a hb
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b)]
      omega
    exact_mod_cast h

set_option maxHeartbeats 2000000 in
private theorem scaledLogInterval {a b : ℕ} (hb : 0 < b) (hba : b ≤ a)
    (hab : a ≤ 2 * b) :
    (logLower a b : ℝ) ≤ (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ∧
    (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ≤ (logLower a b : ℝ) + 17 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbaR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  have habR : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hab
  let t : ℝ := ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ))
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hbaR) (by positivity)
  have ht₃ : t ≤ 1 / 3 := by
    apply (div_le_iff₀ (by positivity : 0 < (a : ℝ) + b)).2
    linarith
  have ht : t < 1 := by linarith
  have hratio : (1 + t) / (1 - t) = (a : ℝ) / (b : ℝ) := by
    dsimp [t]
    have habpos : (a : ℝ) + b ≠ 0 := by positivity
    have hdiv : 1 - ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) ≠ 0 := sub_ne_zero.mpr ht.ne'
    field_simp [habpos, ne_of_gt hbR, hdiv]
    ring
  let f : ℕ → ℝ := fun i ↦ 2 * (logScale : ℝ) * (t ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
  have hterms (i : ℕ) :
      (logTerm a b i : ℝ) ≤ f i ∧ f i ≤ (logTerm a b i : ℝ) + 1 := by
    have hden : 0 < (2 * i + 1) * (a + b) ^ (2 * i + 1) := by positivity
    have hfrac :
        ((2 * logScale * (a - b) ^ (2 * i + 1) : ℕ) : ℝ) /
          (((2 * i + 1) * (a + b) ^ (2 * i + 1) : ℕ) : ℝ) = f i := by
      push_cast [Nat.cast_sub hba]
      dsimp [f, t]
      rw [div_pow]
      have hplus : (a : ℝ) + b ≠ 0 := by positivity
      have hi : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hi ⊢
      field_simp [hplus, hi]
    simpa only [logTerm, hfrac] using
      castDivBounds (2 * logScale * (a - b) ^ (2 * i + 1)) _ hden
  have hsumLo : (logLower a b : ℝ) ≤ ∑ i ∈ Finset.range 16, f i := by
    unfold logLower
    push_cast
    exact Finset.sum_le_sum (fun i _ ↦ (hterms i).1)
  have hsumHi : (∑ i ∈ Finset.range 16, f i) ≤ (logLower a b : ℝ) + 16 := by
    calc
      (∑ i ∈ Finset.range 16, f i) ≤ ∑ i ∈ Finset.range 16, ((logTerm a b i : ℝ) + 1) :=
        Finset.sum_le_sum (fun i _ ↦ (hterms i).2)
      _ = (logLower a b : ℝ) + 16 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
        simp only [logLower, Nat.cast_sum, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have hscale : 0 ≤ 2 * (logScale : ℝ) := by positivity
  have htail : 2 * (logScale : ℝ) * (t ^ 33 / (1 - t ^ 2)) ≤ 1 := by
    have hpow : t ^ 33 ≤ (1 / 3 : ℝ) ^ 33 := pow_le_pow_left₀ ht₀ ht₃ _
    have hsq : t ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ ht₀ ht₃ _
    have hbottom : 0 < 1 - t ^ 2 := by norm_num at hsq; linarith
    rw [← mul_div_assoc, div_le_iff₀ hbottom]
    norm_num [logScale] at hpow hsq ⊢
    linarith
  have hlo := mul_le_mul_of_nonneg_left (Real.sum_range_le_log_div ht₀ ht 16) hscale
  have hhi := mul_le_mul_of_nonneg_left (Real.log_div_le_sum_range_add ht₀ ht 16) hscale
  rw [hratio] at hlo hhi
  rw [mul_add] at hhi
  rw [Finset.mul_sum] at hlo hhi
  change (∑ i ∈ Finset.range 16, f i) ≤ _ at hlo
  change _ ≤ (∑ i ∈ Finset.range 16, f i) + _ at hhi
  constructor
  · have hlocal : (∑ i ∈ Finset.range 16, f i) ≤ (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) := by
      linarith only [hlo]
    exact hsumLo.trans hlocal
  · have hlocal : (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ≤
        (∑ i ∈ Finset.range 16, f i) + 1 := by
      linarith only [hhi, htail]
    linarith only [hlocal, hsumHi]

/-- Dyadic lower and upper bounds for log n, with common denominator 2^48. -/
def pack (n : ℕ) : ℕ × ℕ :=
  let e := n.log2
  let lo := e * 195103586505159 + logLower n (2^e)
  (lo, lo + 17*(e+1))

theorem pack_sound (n : ℕ) (hn : 0 < n) :
    ((pack n).1 : ℝ) / 281474976710656 ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ ((pack n).2 : ℝ) / 281474976710656 := by
  let e := Nat.log 2 n
  have he : 2^e ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have he' : n ≤ 2 * 2^e := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    simpa [e, pow_succ, Nat.mul_comm] using h.le
  have h := scaledLogInterval (a := n) (b := 2^e) (by positivity) he he'
  have htwo := scaledLogInterval (a := 2) (b := 1) (by decide) (by decide) (by decide)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have htwoVal : logLower 2 1 = 195103586505159 := by decide +kernel
  rw [htwoVal] at htwo
  norm_num only [Nat.cast_one, Nat.cast_ofNat, div_one] at htwo
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_div hnR.ne' (by positivity), Real.log_pow] at h
  have h2lo := mul_le_mul_of_nonneg_left htwo.1 (Nat.cast_nonneg e (α := ℝ))
  have h2hi := mul_le_mul_of_nonneg_left htwo.2 (Nat.cast_nonneg e (α := ℝ))
  simp only [pack, Nat.log2_eq_log_two]
  change (((e * 195103586505159 + logLower n (2^e) : ℕ) : ℝ) / (logScale : ℝ) ≤ _) ∧
    (_ ≤ ((e * 195103586505159 + logLower n (2^e) + 17*(e+1) : ℕ) : ℝ) / (logScale : ℝ))
  push_cast
  have hscale : 0 < (logScale : ℝ) := by norm_num [logScale]
  exact ⟨(div_le_iff₀ hscale).mpr (by nlinarith only [h.1, h2lo]),
    (le_div_iff₀ hscale).mpr (by nlinarith only [h.2, h2hi])⟩

theorem of_box (n lo hi : ℕ) (hn : 0 < n) (check : pack n = (lo, hi)) :
    (lo : ℝ) / 281474976710656 ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ (hi : ℝ) / 281474976710656 := by
  simpa only [check] using pack_sound n hn

end BmorModFour.LogOracle
