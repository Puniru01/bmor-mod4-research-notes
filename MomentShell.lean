import SeedArithmetic
import MomentCubic
import MomentDefinitions
import LogSumOracle
import SeedPrimePowers

open scoped BigOperators
open BmorModFour.Moments BmorModFour.Quotient BmorModFour.LogSumOracle

namespace BmorModFour.MomentSeed

def raw (s : Finset ℕ) : Quad :=
  (s.card, ∑ i ∈ s, i, ∑ i ∈ s, i^2, ∑ i ∈ s, i^3)

def shell (a l x : ℕ) := lanePrimes a x \ lanePrimes a l

private theorem lane_subset (a : ℕ) {l x : ℕ} (h : l ≤ x) : lanePrimes a l ⊆ lanePrimes a x :=
  Finset.filter_subset_filter _ (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ h)))

theorem raw_lane {a : ℕ} (ha : a < 4) (x : ℕ) : raw (lanePrimes a x) = primeQuad x a := by
  have j (k : ℕ) : (∑ i ∈ lanePrimes a x, i^k) = primeMoment x a k := by
    unfold primeMoment lanePrimes residues
    simp only [Finset.sum_filter, Nat.mod_eq_of_lt ha]
    apply Finset.sum_congr rfl
    intro i _
    change (if i % 4 = a then (if i.Prime then i^k else 0) else 0) =
      (if i % 4 = a ∧ i.Prime then i^k else 0)
    by_cases hm : i % 4 = a <;> simp [hm]
  exact Prod.ext (by simpa [raw, primeQuad] using j 0) (Prod.ext
    (by simpa [raw, primeQuad] using j 1) (Prod.ext (j 2) (j 3)))

theorem raw_shell {a l x : ℕ} (ha : a < 4) (hl : l ≤ x) :
    raw (shell a l x) = subRow (primeQuad x a) (primeQuad l a) := by
  rw [← raw_lane ha, ← raw_lane ha]
  have sub := lane_subset a hl
  have diff (f : ℕ → ℕ) : (∑ i ∈ shell a l x, f i) =
      (∑ i ∈ lanePrimes a x, f i) - ∑ i ∈ lanePrimes a l, f i := by
    have h := Finset.sum_sdiff sub (f:=f)
    change (∑ i ∈ lanePrimes a x \ lanePrimes a l, f i) = _
    omega
  exact Prod.ext (Finset.card_sdiff_of_subset sub) (Prod.ext (diff id)
    (Prod.ext (diff fun i => i^2) (diff fun i => i^3)))

private theorem central_spec (s : Finset ℕ) (c : ℕ) :
    let u := fun i : ℕ => 2/(c:ℝ)*i - 1
    let m := central c (raw s)
    (∑ i ∈ s, u i) = (m.1 : ℝ) ∧ (∑ i ∈ s, (u i)^2) = (m.2.1 : ℝ) ∧
    (∑ i ∈ s, (u i)^3) = (m.2.2 : ℝ) := by
  dsimp only [central, raw]
  push_cast
  set k : ℝ := 2/c
  constructor
  · simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor
  · calc
      _ = ∑ i ∈ s, (k^2*(i:ℝ)^2 - 2*k*i + 1) := Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  · calc
      _ = ∑ i ∈ s, (k^3*(i:ℝ)^3 - 3*k^2*i^2 + 3*k*i - 1) := Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem logSumData_eq (a b k : ℕ) :
    logSumData a b k = ∑ i ∈ Finset.range k, logTermData a b i := by
  induction k with
  | zero => simp [logSumData]
  | succ k ih => simp only [logSumData, Finset.sum_range_succ, ih]

private theorem seedLogQ_eq (n : ℕ) : seedLogQ n = logQ n := by
  dsimp only [seedLogQ]
  rw [logSumData_eq]
  rfl

private theorem block_sound (s : Finset ℕ) (c : ℕ) (hc : 0 < c)
    (hi : ∀ i ∈ s, 2/(c:ℝ)*i - 1 ∈ Set.Icc (-(1/3) : ℝ) (1/3)) :
    ((box c (raw s)).1 : ℝ) ≤ ∑ i ∈ s, Real.log i ∧
    (∑ i ∈ s, Real.log i) ≤ ((box c (raw s)).2 : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp [box, central, raw]
  let u := fun i : ℕ => 2/(c:ℝ)*i - 1
  have hh := Cubic.sum_log_cubic s u hn hi
  have cs := central_spec s c
  change (∑ i ∈ s, u i) = _ ∧ (∑ i ∈ s, u i^2) = _ ∧ (∑ i ∈ s, u i^3) = _ at cs
  have hl := hh.1
  have hu := hh.2
  simp only [Cubic.lower, Cubic.upper, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.mul_sum, cs.1, cs.2.1, cs.2.2] at hl hu
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have shift (i : ℕ) (his : i ∈ s) : Real.log (i:ℝ) = Real.log (c:ℝ) - Real.log 2 + Real.log (1+u i) := by
    have hz : i ≠ 0 := by
      rintro rfl
      have bad := (hi 0 his).1
      norm_num at bad
    have hi' : (i:ℝ) ≠ 0 := by exact_mod_cast hz
    rw [show 1+u i = (2*(i:ℝ))/(c:ℝ) by dsimp [u]; ring,
      Real.log_div (mul_ne_zero (by norm_num) hi') hc', Real.log_mul (by norm_num) hi']
    ring
  have sumShift : (∑ i ∈ s, Real.log i) =
      (s.card:ℝ)*(Real.log c - Real.log 2) + ∑ i ∈ s,Real.log (1+u i) := by
    calc
      _ = ∑ i ∈ s, (Real.log (c:ℝ) - Real.log 2 + Real.log (1+u i)) :=
        Finset.sum_congr rfl shift
      _ = _ := by simp [Finset.sum_add_distrib, mul_sub]
  have hcLog := logQ_sound hc
  have h2Log := logQ_sound (by decide : 0 < 2)
  have bLo := mul_le_mul_of_nonneg_left (sub_le_sub hcLog.1 h2Log.2) (by positivity : 0 ≤ (s.card:ℝ))
  have bHi := mul_le_mul_of_nonneg_left (sub_le_sub hcLog.2 h2Log.1) (by positivity : 0 ≤ (s.card:ℝ))
  rw [sumShift]
  simp only [box, seedLogQ_eq, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_natCast, show (raw s).1 = s.card from rfl]
  exact ⟨add_le_add bLo hl, add_le_add bHi hu⟩

theorem dyadic_shell {a x : ℕ} (ha : a < 4) :
    let l := x/2
    let b := box (l+x+1) (subRow (primeQuad x a) (primeQuad l a))
    (b.1 : ℝ) ≤ theta a x - theta a l ∧ theta a x - theta a l ≤ (b.2 : ℝ) := by
  let l := x/2
  have hl : l ≤ x := Nat.div_le_self _ _
  let c := l+x+1
  have hc : 0 < c := Nat.succ_pos _
  have radius (i) (hm : i ∈ shell a l x) :
      2/(c:ℝ)*i-1 ∈ Set.Icc (-(1/3) : ℝ) (1/3) := by
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hm
    have hix : i ≤ x := Nat.le_of_lt_succ
      (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    have hil : l < i := by
      by_contra! h
      apply hn
      obtain ⟨⟨_,hr⟩,hp⟩ := (show (i ≤ x ∧ i%4=a%4) ∧ i.Prime by simpa [lanePrimes,residues] using hx)
      simpa [lanePrimes,residues] using And.intro (And.intro h hr) hp
    have lim1 : 2*c ≤ 6*i := by dsimp [c,l] at *; omega
    have lim2 : 6*i ≤ 4*c := by dsimp [c,l] at *; omega
    have cpos : (0:ℝ) < c := by exact_mod_cast hc
    have lim1' : 2*(c:ℝ) ≤ 6*i := by exact_mod_cast lim1
    have lim2' : 6*(i:ℝ) ≤ 4*c := by exact_mod_cast lim2
    have low : (2/3:ℝ) ≤ (2*i)/c := (le_div_iff₀ cpos).2 (by linarith only [lim1'])
    have high : (2*(i:ℝ))/c ≤ 4/3 := (div_le_iff₀ cpos).2 (by linarith only [lim2'])
    rw [div_mul_eq_mul_div]
    exact ⟨by linarith only [low], by linarith only [high]⟩
  have b := block_sound (shell a l x) c hc radius
  rw [raw_shell ha hl] at b
  have diff := Finset.sum_sdiff (lane_subset a hl) (f := fun i : ℕ => Real.log (i:ℝ))
  change (∑ i ∈ shell a l x, Real.log i) + theta a l = theta a x at diff
  dsimp only
  rw [show theta a x - theta a l = ∑ i ∈ shell a l x,Real.log i by linarith only [diff]]
  exact b

end BmorModFour.MomentSeed
