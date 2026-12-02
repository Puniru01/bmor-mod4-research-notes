import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace BmorModFour.ResidueLog

noncomputable def primitive (x : ℝ) : ℝ := x * Real.log x - x

private theorem deriv_primitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt primitive (Real.log x) x := by
  have h := (Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id x)
  change HasDerivAt primitive (Real.log x + 1 - 1) x at h
  simpa only [add_sub_cancel_right] using h

/-- The integral of log over the length-four interval about c is at most
four times its value at the midpoint. -/
theorem midpoint {c : ℝ} (hc : 2 < c) :
    primitive (c + 2) - primitive (c - 2) ≤ 4 * Real.log c := by
  let g (h : ℝ) := primitive (c + h) - primitive (c - h) - h * (2 * Real.log c)
  let d (h : ℝ) := Real.log (c + h) + Real.log (c - h) - 2 * Real.log c
  have derivG (h : ℝ) (hh : h ∈ Set.Icc 0 2) : HasDerivAt g (d h) h := by
    have hp : 0 < c + h := by linarith only [hh.1, hc]
    have hm : 0 < c - h := by linarith only [hh.2, hc]
    have h₁ := (deriv_primitive hp).comp h ((hasDerivAt_id h).const_add c)
    have h₂ := (deriv_primitive hm).comp h ((hasDerivAt_const h c).sub (hasDerivAt_id h))
    have h₃ := (hasDerivAt_id h).mul_const (2 * Real.log c)
    have hder := (h₁.sub h₂).sub h₃
    change HasDerivAt g (Real.log (c + h) * 1 - Real.log (c - h) * (0 - 1) -
      1 * (2 * Real.log c)) h at hder
    convert hder using 1
    dsimp [d]
    ring
  have hg : AntitoneOn g (Set.Icc 0 2) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc _ _)
    · exact fun h hh => (derivG h hh).continuousAt.continuousWithinAt
    · exact fun h hh => (derivG h (interior_subset hh)).hasDerivWithinAt
    · intro h hh
      have hi : h ∈ Set.Icc (0 : ℝ) 2 := interior_subset hh
      have hp : 0 < c + h := by linarith only [hi.1, hc]
      have hm : 0 < c - h := by linarith only [hi.2, hc]
      have hc₀ : 0 < c := by linarith
      have hab : (c + h) * (c - h) ≤ c * c := by nlinarith only [sq_nonneg h]
      have hz := Real.log_le_log (mul_pos hp hm) hab
      rw [Real.log_mul hp.ne' hm.ne', Real.log_mul hc₀.ne' hc₀.ne'] at hz
      dsimp [d]
      linarith only [hz]
  have h := hg (show (0 : ℝ) ∈ Set.Icc 0 2 by constructor <;> norm_num)
    (show (2 : ℝ) ∈ Set.Icc 0 2 by constructor <;> norm_num) (by norm_num)
  dsimp [g] at h
  simp only [add_zero, sub_zero, sub_self, zero_mul] at h
  linarith only [h]

/-- Composite trapezoidal upper bound for one right-endpoint log term. -/
theorem trapezoid {u : ℝ} (hu : 0 < u) :
    4 * Real.log (u + 4) ≤ primitive (u + 4) - primitive u +
      2 * (Real.log (u + 4) - Real.log u) := by
  have ht : 0 < u + 4 := by linarith
  have hn : 0 ≤ 4 / u := by positivity
  have h := Real.le_log_one_add_of_nonneg hn
  have e₁ : 1 + 4 / u = (u + 4) / u := by field_simp
  have e₂ : 2 * (4 / u) / (4 / u + 2) = 4 / (u + 2) := by
    field_simp
    ring
  rw [e₁, e₂, Real.log_div ht.ne' hu.ne'] at h
  have hb := (div_le_iff₀ (by linarith : 0 < u + 2)).1 h
  dsimp [primitive]
  nlinarith only [hb]

noncomputable def tail (l : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, Real.log (l + 4 * ((j : ℝ) + 1))

def endpoint (l : ℝ) (m : ℕ) : ℝ := l + 4 * (m : ℝ)

noncomputable def upper (l r : ℝ) : ℝ :=
  (primitive r - primitive l) / 4 + (Real.log r - Real.log l) / 2

theorem upper_formula (l r : ℝ) :
    upper l r = ((r + 2) * Real.log r - (l + 2) * Real.log l - (r - l)) / 4 := by
  unfold upper primitive
  ring

theorem endpoint_bounds {l : ℝ} (hl : 0 < l) (m : ℕ) :
    (primitive (endpoint l m + 2) - primitive (l + 2)) / 4 ≤ tail l m ∧
      tail l m ≤ upper l (endpoint l m) := by
  induction m with
  | zero => simp [tail, endpoint, upper]
  | succ m ih =>
    let u := endpoint l m
    have hu : 0 < u := by dsimp [u, endpoint]; positivity
    have e : endpoint l (m + 1) = u + 4 := by simp [u, endpoint]; ring
    have t : tail l (m + 1) = tail l m + Real.log (u + 4) := by
      simp only [tail, Finset.sum_range_succ]
      congr 2
      dsimp [u, endpoint]
      ring
    have hlo := midpoint (c := u + 4) (by linarith only [hu])
    rw [show u + 4 - 2 = u + 2 by ring] at hlo
    have hhi := trapezoid hu
    change (primitive (u + 2) - primitive (l + 2)) / 4 ≤ tail l m ∧
      tail l m ≤ upper l u at ih
    rw [e, t]
    unfold upper at *
    exact ⟨by linarith only [ih.1, hlo], by linarith only [ih.2, hhi]⟩

/-- The difference between the shifted midpoint and trapezoid primitives
at one endpoint lies between zero and its reciprocal. -/
private theorem offset {x : ℝ} (hx : 0 < x) :
    0 ≤ primitive (x + 2) - primitive x - 2 * Real.log x ∧
    primitive (x + 2) - primitive x - 2 * Real.log x ≤ 4 / x := by
  have hp : 0 < x + 2 := by linarith
  have low := Real.one_sub_inv_le_log_of_pos (div_pos hp hx)
  have high := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hp.ne' hx.ne', inv_div] at low
  rw [Real.log_div hp.ne' hx.ne'] at high
  have hl := mul_le_mul_of_nonneg_left low hp.le
  have hh := mul_le_mul_of_nonneg_left high hp.le
  have e₁ : (x + 2) * (1 - x / (x + 2)) = 2 := by field_simp; ring
  have e₂ : (x + 2) * ((x + 2) / x - 1) = 2 + 4 / x := by field_simp; ring
  rw [e₁] at hl
  rw [e₂] at hh
  dsimp [primitive]
  exact ⟨by nlinarith only [hl], by nlinarith only [hh]⟩

theorem tail_bounds {l : ℝ} (hl : 0 < l) (m : ℕ) :
    upper l (endpoint l m) - 1 / l ≤ tail l m ∧ tail l m ≤ upper l (endpoint l m) := by
  obtain ⟨hlo, hhi⟩ := endpoint_bounds hl m
  have hr : 0 < endpoint l m := by dsimp [endpoint]; positivity
  have left := (offset hl).2
  have right := (offset hr).1
  rw [show (4 : ℝ) / l = 4 * (1 / l) by ring] at left
  exact ⟨by unfold upper; linarith only [hlo, left, right], hhi⟩

noncomputable def residueSum (a n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 4 = a % 4), Real.log (k : ℝ)

private theorem step {a n : ℕ} (h : n % 4 = a % 4) :
    residueSum a (n + 4) = residueSum a n + Real.log ((n + 4 : ℕ) : ℝ) := by
  have h₁ : (n + 1) % 4 ≠ a % 4 := by omega
  have h₂ : (n + 2) % 4 ≠ a % 4 := by omega
  have h₃ : (n + 3) % 4 ≠ a % 4 := by omega
  have h₄ : (n + 4) % 4 = a % 4 := by omega
  unfold residueSum
  simp only [Finset.sum_filter]
  rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun k : ℕ => if k % 4 = a % 4 then Real.log (k : ℝ) else 0) (n + 3),
    Finset.sum_range_succ (f := fun k : ℕ => if k % 4 = a % 4 then Real.log (k : ℝ) else 0) (n + 2),
    Finset.sum_range_succ (f := fun k : ℕ => if k % 4 = a % 4 then Real.log (k : ℝ) else 0) (n + 1)]
  simp only [h₁, h₂, h₃, h₄, ite_false, ite_true, add_zero]

theorem split {a l : ℕ} (ha : l % 4 = a % 4) (m : ℕ) :
    residueSum a (l + 4 * m) = residueSum a l + tail (l : ℝ) m := by
  induction m with
  | zero => simp [tail]
  | succ m ih =>
    have hmod : (l + 4 * m) % 4 = a % 4 := by omega
    rw [show l + 4 * (m + 1) = (l + 4 * m) + 4 by omega, step hmod, ih]
    simp only [tail, Finset.sum_range_succ]
    have he : ((l + 4 * m + 4 : ℕ) : ℝ) = (l : ℝ) + 4 * ((m : ℝ) + 1) := by push_cast; ring
    rw [he]
    ring

/-- A direct prefix-sum form for the quotient recurrence. Between consecutive
members of a residue class, its logarithmic sum is constant. -/
theorem residue_bounds {a l m n : ℕ} (hl : 0 < l) (ha : l % 4 = a % 4)
    (hlo : l + 4 * m ≤ n) (hhi : n < l + 4 * m + 4) :
    let r := ((l + 4 * m : ℕ) : ℝ)
    residueSum a l + upper (l : ℝ) r - 1 / (l : ℝ) ≤ residueSum a n ∧
      residueSum a n ≤ residueSum a l + upper (l : ℝ) r := by
  let r : ℕ := l + 4 * m
  have hmod : r % 4 = a % 4 := by dsimp [r]; omega
  have hs : residueSum a n = residueSum a r := by
    unfold residueSum
    apply Finset.sum_congr _ (by intros; rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    change r ≤ n at hlo
    change n < r + 4 at hhi
    omega
  dsimp only
  rw [hs, show residueSum a r = residueSum a l + tail (l : ℝ) m from split ha m]
  have e : endpoint (l : ℝ) m = ((l + 4 * m : ℕ) : ℝ) := by dsimp [endpoint]; push_cast; ring
  have hb := tail_bounds (show (0 : ℝ) < (l : ℝ) by exact_mod_cast hl) m
  rw [e] at hb
  exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩

/-- An interval checker can pass outward-rounded bounds for the initial
prefix and the two endpoint logarithms directly. -/
theorem of_log_intervals {a l m n : ℕ} (hl : 0 < l) (ha : l % 4 = a % 4)
    (hlo : l + 4 * m ≤ n) (hhi : n < l + 4 * m + 4)
    {pLo pHi lLo lHi rLo rHi : ℝ}
    (hp : pLo ≤ residueSum a l ∧ residueSum a l ≤ pHi)
    (hL : lLo ≤ Real.log (l : ℝ) ∧ Real.log (l : ℝ) ≤ lHi)
    (hR : rLo ≤ Real.log ((l + 4 * m : ℕ) : ℝ) ∧ Real.log ((l + 4 * m : ℕ) : ℝ) ≤ rHi) :
    let r := ((l + 4 * m : ℕ) : ℝ)
    pLo + ((r + 2) * rLo - ((l : ℝ) + 2) * lHi - (r - l)) / 4 - 1 / (l : ℝ) ≤ residueSum a n ∧
    residueSum a n ≤ pHi + ((r + 2) * rHi - ((l : ℝ) + 2) * lLo - (r - l)) / 4 := by
  let r := ((l + 4 * m : ℕ) : ℝ)
  have h := residue_bounds hl ha hlo hhi
  dsimp only at h ⊢
  rw [upper_formula] at h
  have hrc : 0 ≤ r + 2 := by dsimp [r]; positivity
  have hlc : 0 ≤ (l : ℝ) + 2 := by positivity
  constructor
  · linarith only [h.1, hp.1, mul_le_mul_of_nonneg_left hR.1 hrc, mul_le_mul_of_nonneg_left hL.2 hlc]
  · linarith only [h.2, hp.2, mul_le_mul_of_nonneg_left hR.2 hrc, mul_le_mul_of_nonneg_left hL.1 hlc]

end BmorModFour.ResidueLog
