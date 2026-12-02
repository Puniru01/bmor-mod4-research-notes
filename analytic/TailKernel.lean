import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BmorSharpFour

noncomputable def pTerm (t : ℝ) : ℝ :=
  (1 / Real.pi) * ((t / 2) ^ 2 / 2 + Real.log 4 * (t / 2)) -
    0.416 * (t / 2) + 1.922 * Real.log 4 + 11.232

noncomputable def extra (t h : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (2.62 * Real.log 4 + 11.78) + 0.012 + 7 * (t + 2 * h)

noncomputable def low (t s h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((1 + h ^ 2 / 8) * pTerm t + extra t h / s) +
    (1 / 2 : ℝ) * t ^ 2 / (8 * Real.pi) + t / s + 1

noncomputable def high (t s h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.exp (h / 2) * (1 + h ^ 2 / 8) * pTerm t + extra t h / s) +
    (1 / 2 : ℝ) * Real.exp h * (t + 2 * h) ^ 2 / (8 * Real.pi) + (1 + 1.2 * h)

def envelope (t : ℝ) : ℝ := 0.04 * t ^ 2 + 0.008 * t + 8.01

private theorem normalized_le {t s h : ℝ} (ht : 1 ≤ t) (hs : 890000 ≤ s)
    (h0 : 0 ≤ h) (hh : h ≤ 0.000003) :
    low t s h ≤ envelope t ∧ high t s h ≤ envelope t := by
  let P : ℝ := 0.03985 * t ^ 2 + 0.015 * t + 14
  have ht0 : 0 ≤ t := by linarith
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hl : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hpi := Real.pi_gt_d2
  have hi : 1 / Real.pi ≤ 0.3185 := (div_le_iff₀ Real.pi_pos).2 (by linarith only [hpi])
  have hA0 : 0 ≤ (t / 2) ^ 2 / 2 + Real.log 4 * (t / 2) := by positivity
  have hpiT := mul_le_mul_of_nonneg_right hi hA0
  have hlogT := mul_le_mul_of_nonneg_right hl ht0
  have hp1 : (1 / Real.pi) * ((t / 2) ^ 2 / 2 + Real.log 4 * (t / 2)) ≤
      0.3185 * ((t / 2) ^ 2 / 2 + 1.4 * (t / 2)) := by
    apply hpiT.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    linarith only [hlogT]
  have hp : pTerm t ≤ P := by
    dsimp [pTerm, P]
    nlinarith only [hp1, hl, sq_nonneg t, ht0]
  have hex : extra t h ≤ 26 + 7 * t := by dsimp [extra]; linarith
  have hs0 : 0 < s := by linarith
  have hu : 0 ≤ 26 + 7 * t := by positivity
  have hediv : extra t h / s ≤ (26 + 7 * t) / 890000 :=
    (div_le_div_of_nonneg_right hex hs0.le).trans
      (div_le_div_of_nonneg_left hu (by norm_num) hs)
  have htdiv : t / s ≤ t / 890000 := div_le_div_of_nonneg_left ht0 (by norm_num) hs
  have hE : Real.exp h ≤ 1.00001 := by
    refine (Real.exp_bound_div_one_sub_of_interval h0 (by linarith)).trans ?_
    apply (div_le_iff₀ (by linarith : 0 < 1 - h)).2
    linarith
  have hEH : Real.exp (h / 2) ≤ 1.00001 := (Real.exp_le_exp.mpr (by linarith)).trans hE
  have hfac : 1 + h ^ 2 / 8 ≤ 1.00001 := by
    nlinarith only [pow_le_pow_left₀ h0 hh 2]
  have hfac0 : 0 ≤ 1 + h ^ 2 / 8 := by positivity
  have hprod := mul_le_mul hEH hfac hfac0 (by norm_num : (0 : ℝ) ≤ 1.00001)
  have hhighP : Real.exp (h / 2) * (1 + h ^ 2 / 8) * pTerm t ≤ 1.0001 * P := by
    apply (mul_le_mul_of_nonneg_left hp (by positivity)).trans
    exact mul_le_mul_of_nonneg_right (hprod.trans (by norm_num)) hP0
  have hlowP : (1 + h ^ 2 / 8) * pTerm t ≤ 1.0001 * P := by
    apply (mul_le_mul_of_nonneg_left hp hfac0).trans
    exact mul_le_mul_of_nonneg_right (hfac.trans (by norm_num)) hP0
  have htplus : t + 2 * h ≤ 1.00001 * t := by linarith
  have htplusSq := pow_le_pow_left₀ (by positivity : 0 ≤ t + 2 * h) htplus 2
  have hcomp := mul_le_mul hE htplusSq (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1.00001)
  have hquad : Real.exp h * (t + 2 * h) ^ 2 ≤ 1.0001 * t ^ 2 := by
    nlinarith only [hcomp, sq_nonneg t]
  have hInv : 1 / (8 * Real.pi) ≤ 0.03985 := (div_le_iff₀ (by positivity)).2 (by linarith only [hpi])
  have hQ₁ : t ^ 2 / (8 * Real.pi) ≤ 0.03985 * t ^ 2 := by
    calc
      _ = (1 / (8 * Real.pi)) * t ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hInv (sq_nonneg _)
  have hQ₂ : Real.exp h * (t + 2 * h) ^ 2 / (8 * Real.pi) ≤ 0.03986 * t ^ 2 := by
    calc
      _ = (1 / (8 * Real.pi)) * (Real.exp h * (t + 2 * h) ^ 2) := by ring
      _ ≤ 0.03985 * (1.0001 * t ^ 2) := mul_le_mul hInv hquad (by positivity) (by norm_num)
      _ ≤ _ := by nlinarith only [sq_nonneg t]
  constructor
  · dsimp [low, envelope]
    rw [show (1 / 2 : ℝ) * t ^ 2 / (8 * Real.pi) = (1 / 2) * (t ^ 2 / (8 * Real.pi)) by ring]
    calc
      _ ≤ (1 / 2 : ℝ) * (1.0001 * P + (26 + 7 * t) / 890000) +
          (1 / 2) * (0.03985 * t ^ 2) + t / 890000 + 1 := by gcongr
      _ ≤ _ := by dsimp [P]; nlinarith only [sq_nonneg t, ht0]
  · dsimp [high, envelope]
    rw [show (1 / 2 : ℝ) * Real.exp h * (t + 2 * h) ^ 2 / (8 * Real.pi) =
      (1 / 2) * (Real.exp h * (t + 2 * h) ^ 2 / (8 * Real.pi)) by ring]
    calc
      _ ≤ (1 / 2 : ℝ) * (1.0001 * P + (26 + 7 * t) / 890000) +
          (1 / 2) * (0.03986 * t ^ 2) + (1 + 1.2 * 0.000003) := by gcongr
      _ ≤ _ := by dsimp [P]; nlinarith only [sq_nonneg t, ht0]

private theorem log_threshold : Real.log (800000000000 : ℝ) ≤ 27.5 := by
  have ha : (800000000000 : ℝ) ≤ (73 / 100 : ℝ) * 2 ^ 40 := by norm_num
  have h := Real.log_le_log (by norm_num) ha
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  have hr := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 73 / 100)
  norm_num at h
  linarith [Real.log_two_lt_d9]

private theorem envelope_absorb {x : ℝ} (hx : 800000000000 ≤ x) :
    envelope (Real.log x) * (840 * Real.log x) ≤ Real.sqrt x := by
  let A : ℝ := 800000000000
  let t := Real.log x
  let u := (t - Real.log A) / 6
  let z := Real.exp u
  have hA : 0 < A := by norm_num [A]
  have hx0 : 0 < x := by linarith only [hx]
  have ht0 : 0 ≤ t := Real.log_nonneg (by linarith only [hx])
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Real.log_le_log hA hx)) (by norm_num)
  have hz1 : 1 ≤ z := Real.one_le_exp hu
  have hz0 : 0 ≤ z := by linarith
  have ht : t ≤ 27.5 * z := by
    have he : u + 1 ≤ z := Real.add_one_le_exp u
    have hlog : Real.log A ≤ 27.5 := log_threshold
    have hteq : t = Real.log A + 6 * u := by dsimp [u]; ring
    linarith
  have hz6 : z ^ 6 = x / A := by
    change Real.exp u ^ 6 = x / A
    rw [← Real.exp_nat_mul, show ((6 : ℕ) : ℝ) * u = Real.log x - Real.log A by dsimp [u, t]; ring,
      Real.exp_sub, Real.exp_log hx0, Real.exp_log hA]
  have hgrowth : 890000 * z ^ 3 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by positivity) hx0.le).2
    calc
      (890000 * z ^ 3) ^ 2 = (890000 : ℝ) ^ 2 * z ^ 6 := by ring
      _ ≤ A * z ^ 6 := mul_le_mul_of_nonneg_right (by norm_num [A]) (by positivity)
      _ = x := by rw [hz6]; field_simp [hA.ne']
  have hz23 : z ^ 2 ≤ z ^ 3 := by nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz1)]
  have hz12 : z ≤ z ^ 2 := by nlinarith only [mul_nonneg hz0 (sub_nonneg.mpr hz1)]
  apply le_trans ?_ hgrowth
  change envelope t * (840 * t) ≤ _
  dsimp [envelope]
  nlinarith only [pow_le_pow_left₀ ht0 ht 3, pow_le_pow_left₀ ht0 ht 2, ht, hz23, hz12, pow_nonneg hz0 3]

/-- The two explicit error factors in the unsimplified Grenié–Molteni bound
at modulus four each imply the BMOR target once x reaches 8 × 10¹¹. -/
theorem absorb_fine {x : ℝ} (hx : 800000000000 ≤ x) :
    let t := Real.log x
    let s := Real.sqrt x
    let h := 2 / s
    s * low t s h ≤ x / (840 * t) ∧ s * high t s h ≤ x / (840 * t) := by
  dsimp only
  have hs : 890000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hs0 : 0 < Real.sqrt x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have ht : 1 ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith only [hx] : 4 ≤ x)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hd : 2 / Real.sqrt x ≤ 0.000003 := (div_le_iff₀ hs0).2 (by linarith only [hs])
  have hb := normalized_le ht hs (by positivity : 0 ≤ 2 / Real.sqrt x) hd
  have grow := envelope_absorb hx
  have hden : 0 < 840 * Real.log x := by linarith
  have absorb (e : ℝ) (he : e ≤ envelope (Real.log x)) :
      Real.sqrt x * e ≤ x / (840 * Real.log x) := by
    apply (le_div_iff₀ hden).2
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right he hden.le).trans grow)
      (Real.sqrt_nonneg x)).trans_eq (Real.mul_self_sqrt hx0)
  exact ⟨absorb _ hb.1, absorb _ hb.2⟩

/-- The right-hand side of `part2_norm_error_bound` after setting d = 4. -/
noncomputable def rawBounds (x v : ℝ) : Prop :=
  let c : ℝ := min (2 : ℝ) 32
  let δ := c / Real.sqrt x
  let p := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log 4 * Real.log (2 / δ)) -
    0.416 * Real.log (2 / δ) + 1.922 * Real.log 4 + 11.232
  let e := (3 / 2 : ℝ) * (2.62 * Real.log 4 + 11.78) + 0.012 +
    5 * (Real.log x + 2 * δ) + (Real.log 4 / Real.log 2) * (Real.log x + 2 * δ)
  let φ : ℝ := 2
  let lo := ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p + e / Real.sqrt x) +
    (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
    (1 / φ) * (Real.log 4 / Real.log 2) * Real.log x / Real.sqrt x + c / φ
  let hi := ((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p + e / Real.sqrt x) +
    (1 / φ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
    (c / φ) * (1 + 1.2 * δ)
  x / φ - Real.sqrt x * lo ≤ v ∧ v ≤ x / φ + Real.sqrt x * hi

theorem from_raw {x v : ℝ} (hx : 800000000000 ≤ x) (raw : rawBounds x v) :
    |v - x / 2| ≤ x / (840 * Real.log x) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hs0 := (Real.sqrt_pos.mpr hx0).ne'
  have ratio : Real.log 4 / Real.log 2 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, div_eq_iff (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    norm_num
  have rough : Real.log (2 / (2 / Real.sqrt x)) = Real.log x / 2 := by
    rw [show (2 : ℝ) / (2 / Real.sqrt x) = Real.sqrt x by field_simp]
    exact Real.log_sqrt hx0.le
  have combine (b w : ℝ) : b + 5 * w + 2 * w = b + 7 * w := by ring
  simp only [rawBounds, min_eq_left (by norm_num : (2 : ℝ) ≤ 32), ratio, rough, combine,
    show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] at raw
  change x / 2 - Real.sqrt x * low (Real.log x) (Real.sqrt x) (2 / Real.sqrt x) ≤ v ∧
    v ≤ x / 2 + Real.sqrt x * high (Real.log x) (Real.sqrt x) (2 / Real.sqrt x) at raw
  have bound := absorb_fine hx
  dsimp only at bound
  apply abs_le.mpr
  constructor
  · linarith only [raw.1, bound.1]
  · linarith only [raw.2, bound.2]

end BmorSharpFour

open scoped BigOperators
open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace BmorSharpFour

theorem projectReal {x : ℝ} {a : ℕ} (ha : Nat.Coprime a 4) (hx : 800000000000 ≤ x) :
    |psiAP x 4 a - x / 2| ≤ x / (840 * Real.log x) := by
  have hs : 890000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  apply from_raw hx
  exact part2_norm_error_bound LFunction_ne_zero_of_half_lt_re (d := 4) (by decide) ha
    (by linarith only [hx]) (by norm_num; linarith only [hs])

theorem projectNat (q a n : ℕ) (hq₃ : 3 ≤ q) (hq₄ : q ≤ 4) (heven : Even q)
    (ha : Nat.Coprime a q) (hn : 800000000000 ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / (q.totient : ℝ)| ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  have hq : q = 4 := by obtain ⟨b, hb⟩ := heven; omega
  subst q
  have h := projectReal ha (show (800000000000 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
  unfold psiAP at h
  rw [Nat.floor_natCast] at h
  have hs :
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.ModEq 4 k a), ArithmeticFunction.vonMangoldt k) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 4 = a % 4), ArithmeticFunction.vonMangoldt k := by
    apply Finset.sum_subset
    · intro k hk
      obtain ⟨hi, hmod⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2), hmod⟩
    · intro k hk hnot
      by_cases hk₀ : k = 0
      · subst k; simp
      · obtain ⟨hr, hmod⟩ := Finset.mem_filter.mp hk
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by omega, Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩, hmod⟩))
  rw [← hs]
  exact h

end BmorSharpFour
