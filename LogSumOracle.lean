import LogOracle
import ResidueLogBounds

open scoped BigOperators
open BmorModFour.ResidueLog

namespace BmorModFour.LogSumOracle

def prefixProduct (a l : ℕ) : ℕ :=
  ∏ k ∈ (Finset.range (l+1)).filter (fun k => k % 4 = a % 4), k

private theorem factor_pos {a l k : ℕ} (ha : a = 1 ∨ a = 3)
    (hk : k ∈ (Finset.range (l+1)).filter (fun k => k % 4 = a % 4)) : 0 < k := by
  have h := (Finset.mem_filter.mp hk).2
  rcases ha with rfl | rfl <;> omega

private theorem prefix_pos {a l : ℕ} (ha : a = 1 ∨ a = 3) : 0 < prefixProduct a l :=
  Finset.prod_pos fun _ hk => factor_pos ha hk

theorem prefix_as_log {a l : ℕ} (ha : a = 1 ∨ a = 3) :
    residueSum a l = Real.log (prefixProduct a l : ℝ) := by
  unfold prefixProduct residueSum
  rw [Nat.cast_prod, Real.log_prod]
  intro k hk
  exact_mod_cast (factor_pos ha hk).ne'

/-- The rational endpoints are executable, and their casts enclose the real log. -/
def logQ (n : ℕ) : ℚ × ℚ :=
  (((LogOracle.pack n).1 : ℚ) / 281474976710656, ((LogOracle.pack n).2 : ℚ) / 281474976710656)

theorem logQ_sound {n : ℕ} (hn : 0 < n) :
    ((logQ n).1 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ ((logQ n).2 : ℝ) := by
  simpa only [logQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using LogOracle.pack_sound n hn

/-- Constant-size endpoint formula after computing the short initial product. -/
def bounds (a l n : ℕ) : ℚ × ℚ :=
  let r := l + 4*((n-l)/4)
  let p := logQ (prefixProduct a l)
  let left := logQ l
  let right := logQ r
  let L : ℚ := l
  let R : ℚ := r
  (p.1 + ((R+2)*right.1-(L+2)*left.2-(R-L))/4-1/L,
   p.2 + ((R+2)*right.2-(L+2)*left.1-(R-L))/4)

theorem bounds_sound {a l n : ℕ} (ha : a = 1 ∨ a = 3) (hl : 0 < l)
    (hmod : l % 4 = a % 4) (hln : l ≤ n) :
    ((bounds a l n).1 : ℝ) ≤ residueSum a n ∧ residueSum a n ≤ ((bounds a l n).2 : ℝ) := by
  let m := (n-l)/4
  have hlow : l + 4*m ≤ n := by dsimp [m]; omega
  have hhigh : n < l + 4*m + 4 := by dsimp [m]; omega
  have hp := logQ_sound (prefix_pos (l := l) ha)
  rw [← prefix_as_log ha] at hp
  have hr : 0 < l + 4*m := by omega
  have h := of_log_intervals hl hmod hlow hhigh hp (logQ_sound hl) (logQ_sound hr)
  simpa only [bounds, m, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using h

theorem of_check {a l n : ℕ} {lo hi : ℚ} (ha : a = 1 ∨ a = 3) (hl : 0 < l)
    (hmod : l % 4 = a % 4) (hln : l ≤ n)
    (check : lo ≤ (bounds a l n).1 ∧ (bounds a l n).2 ≤ hi) :
    (lo : ℝ) ≤ residueSum a n ∧ residueSum a n ≤ (hi : ℝ) := by
  have hs := bounds_sound ha hl hmod hln
  exact ⟨(by exact_mod_cast check.1 : (lo : ℝ) ≤ ((bounds a l n).1 : ℝ)).trans hs.1,
    hs.2.trans (by exact_mod_cast check.2)⟩

set_option maxRecDepth 20000 in
theorem one_at_eight_billion :
    43605414751517 / 1000 ≤ residueSum 1 8000000000 ∧
    residueSum 1 8000000000 ≤ 43605414751537 / 1000 := by
  have h := of_check (a := 1) (l := 65) (n := 8000000000)
    (lo := 43605414751517/1000) (hi := 43605414751537/1000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

set_option maxRecDepth 20000 in
theorem three_at_eight_billion :
    43605414763310 / 1000 ≤ residueSum 3 8000000000 ∧
    residueSum 3 8000000000 ≤ 43605414763330 / 1000 := by
  have h := of_check (a := 3) (l := 67) (n := 8000000000)
    (lo := 43605414763310/1000) (hi := 43605414763330/1000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

end BmorModFour.LogSumOracle
