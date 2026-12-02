import MomentShell

open scoped BigOperators
open BmorModFour.Moments BmorModFour.Quotient

namespace BmorModFour.MomentSeed

/-- Successive inclusive endpoints are x, ⌊x/2⌋, ... . -/
def correctRows (a : ℕ) : ℕ → List Quad → Prop
  | x, [] => x ≤ 1
  | x, r :: rs => primeQuad x a = r ∧ correctRows a (x/2) rs

private theorem lane_base (a : ℕ) {x : ℕ} (hx : x ≤ 1) : lanePrimes a x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
  have hpx := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hp2 := hprime.two_le
  omega

theorem rows_head {a x : ℕ} {rs : List Quad} (ha : a < 4) (h : correctRows a x rs) :
    primeQuad x a = rs.headD zeroRow := by
  cases rs with
  | nil =>
    rw [← raw_lane ha, lane_base a h]
    simp [raw,zeroRow]
  | cons r rs => exact h.1

theorem dyadicBox_sound {a : ℕ} (ha : a < 4) {rs : List Quad} {x : ℕ}
    (h : correctRows a x rs) :
    ((dyadicBox x rs).1 : ℝ) ≤ theta a x ∧ theta a x ≤ ((dyadicBox x rs).2 : ℝ) := by
  induction rs generalizing x with
  | nil => simp [dyadicBox,theta,lane_base a h]
  | cons r rs ih =>
    obtain ⟨hr,hrs⟩ := h
    have prior := ih hrs
    have b := dyadic_shell (a:=a) (x:=x) ha
    dsimp only at b
    rw [hr,rows_head ha hrs] at b
    simp only [dyadicBox, Rat.cast_add]
    exact ⟨by linarith only [b.1,prior.1], by linarith only [b.2,prior.2]⟩

/-- The finite mesh accepts a common absolute seed error of 200000. -/
theorem seed_of_checked_box {a : ℕ} (ha : a < 4) (rs : List Quad)
    (h : correctRows a 8000000000 rs)
    (hl : 3999806000 ≤ (dyadicBox 8000000000 rs).1)
    (hh : (dyadicBox 8000000000 rs).2 ≤ 4000064600) :
    |psi a 8000000000 - 4000000000| ≤ 200000 := by
  have hs := dyadicBox_sound ha h
  have hp := seed_proper_powers a
  have hL : (3999806000:ℝ) ≤ ((dyadicBox 8000000000 rs).1 : ℝ) := by exact_mod_cast hl
  have hH : ((dyadicBox 8000000000 rs).2 : ℝ) ≤ (4000064600:ℝ) := by exact_mod_cast hh
  rw [abs_le]
  exact ⟨by linarith only [hL,hs.1,hp.1], by linarith only [hH,hs.2,hp.2]⟩

end BmorModFour.MomentSeed
