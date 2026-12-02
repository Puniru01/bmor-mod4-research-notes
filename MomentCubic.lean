import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Set

namespace BmorModFour.Cubic

noncomputable def upper (x : ℝ) := x - x^2 / 2 + x^3 / 3
noncomputable def lower (x : ℝ) := x - 17*x^2 / 32 + 43*x^3 / 120

private noncomputable def gap (x : ℝ) := upper x - Real.log (1+x)

private theorem gap_deriv (x : ℝ) (hx : 0 < 1+x) :
    HasDerivAt gap (x^3/(1+x)) x := by
  have id' := hasDerivAt_id x
  have log' := ((hasDerivAt_const x (1 : ℝ)).add id').log hx.ne'
  convert (((id'.sub ((id'.pow 2).div_const 2)).add ((id'.pow 3).div_const 3)).sub log') using 1
  · rfl
  · dsimp
    field_simp
    <;> ring

/-- A derivative of the form x³g(x), g ≥ 0, places the minimum at zero. -/
private theorem min_at_zero {f g : ℝ → ℝ}
    (der : ∀ x ∈ Icc (-(1/3) : ℝ) (1/3), HasDerivAt f (x^3 * g x) x)
    (pos : ∀ x ∈ Icc (-(1/3) : ℝ) (1/3), 0 ≤ g x)
    {t : ℝ} (ht : t ∈ Icc (-(1/3) : ℝ) (1/3)) : f 0 ≤ f t := by
  by_cases h : t ≤ 0
  · let D := Icc t 0
    have sub : D ⊆ Icc (-(1/3) : ℝ) (1/3) := fun _ hx => ⟨ht.1.trans hx.1, hx.2.trans (by norm_num)⟩
    have mono : AntitoneOn f D := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t 0)
      (fun x hx => (der x (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (der x (sub (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => by
        have hx' : x ∈ D := interior_subset hx
        have hcube : x^3 ≤ 0 := by
          nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hx'.2]
        exact mul_nonpos_of_nonpos_of_nonneg hcube (pos x (sub hx')))
    exact mono ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  · have ht0 := le_of_not_ge h
    let D := Icc 0 t
    have sub : D ⊆ Icc (-(1/3) : ℝ) (1/3) := fun _ hx => ⟨(by norm_num : -(1/3 : ℝ) ≤ 0).trans hx.1,hx.2.trans ht.2⟩
    have mono : MonotoneOn f D := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun x hx => (der x (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (der x (sub (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => by
        have hx' : x ∈ D := interior_subset hx
        exact mul_nonneg (pow_nonneg hx'.1 _) (pos x (sub hx')))
    exact mono ⟨le_rfl,ht0⟩ ⟨ht0,le_rfl⟩ ht0

private theorem sq_bound {x : ℝ} (hx : x ∈ Icc (-(1/3) : ℝ) (1/3)) : x^2 ≤ 1/9 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]

theorem log_cubic {t : ℝ} (ht : t ∈ Icc (-(1/3) : ℝ) (1/3)) :
    lower t ≤ Real.log (1+t) ∧ Real.log (1+t) ≤ upper t - (3/16)*t^4 := by
  let H := fun x : ℝ => (9/32)*x^4 - (9/40)*x^5 - gap x
  have hH : H 0 ≤ H t := by
    apply min_at_zero (g := fun x => (1-9*x^2)/(8*(1+x))) _ _ ht
    · intro x hx
      have hx0 : 0 < 1+x := by linarith only [hx.1]
      have d := hasDerivAt_id x
      convert ((((d.pow 4).const_mul (9/32)).sub ((d.pow 5).const_mul (9/40))).sub (gap_deriv x hx0)) using 1
      · rfl
      · dsimp
        field_simp
        <;> ring
    · intro x hx
      exact div_nonneg (by linarith only [sq_bound hx]) (by linarith only [hx.1])
  let J := fun x : ℝ => gap x - (3/16)*x^4
  have hJ : J 0 ≤ J t := by
    apply min_at_zero (g := fun x => (1-3*x)/(4*(1+x))) _ _ ht
    · intro x hx
      have hx0 : 0 < 1+x := by linarith only [hx.1]
      convert ((gap_deriv x hx0).sub (((hasDerivAt_id x).pow 4).const_mul (3/16))) using 1
      · rfl
      · dsimp
        field_simp
        <;> ring
    · intro x hx
      exact div_nonneg (by linarith only [hx.2]) (by linarith only [hx.1])
  have major := mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (sq_bound ht)))
    (by linarith only [ht.2] : 0 ≤ (9/32 : ℝ) - 9/40*t)
  simp [H,J,gap,upper] at hH hJ
  unfold upper lower
  exact ⟨by nlinarith only [hH,major], by linarith only [hJ]⟩

/-- Cauchy's correction uses only the second moment and the cardinality. -/
theorem sum_log_cubic {ι : Type*} (s : Finset ι) (u : ι → ℝ) (hn : s.Nonempty)
    (hu : ∀ i ∈ s, u i ∈ Icc (-(1/3) : ℝ) (1/3)) :
    (∑ i ∈ s, lower (u i)) ≤ ∑ i ∈ s, Real.log (1+u i) ∧
    (∑ i ∈ s, Real.log (1+u i)) ≤
      (∑ i ∈ s, upper (u i)) - (3/16) * (∑ i ∈ s, (u i)^2)^2 / s.card := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hn
  have cs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (u i)^2)
  simp only [← pow_mul, Nat.reduceMul] at cs
  have corr : (3/16 : ℝ) * (∑ i ∈ s, (u i)^2)^2 / s.card ≤ (3/16) * ∑ i ∈ s, (u i)^4 := by
    apply (div_le_iff₀ hc).mpr
    nlinarith only [cs]
  refine ⟨Finset.sum_le_sum fun i hi => (log_cubic (hu i hi)).1, ?_⟩
  have ub := Finset.sum_le_sum (s := s) fun i hi => (log_cubic (hu i hi)).2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at ub
  linarith only [ub,corr]

end BmorModFour.Cubic
