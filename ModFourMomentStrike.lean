import round6.SieveSemantics

open Finset MertensWindow.QuotientSieve

namespace BmorModFour.PrimeMoments

/-- Contribution of one positive integer to a power moment in one residue class. -/
def laneTerm (a j n : ℕ) : ℕ := if n % 4 = a then n^j else 0

/-- Exact state immediately before removing composites with least factor p. -/
def moment (p v a j : ℕ) : ℕ := ∑ n ∈ kept p v, laneTerm a j n

def primeMoment (v a j : ℕ) : ℕ :=
  ∑ n ∈ range (v+1), if n % 4 = a ∧ n.Prime then n^j else 0

private theorem modFour_odd {p : ℕ} (ho : p % 2 = 1) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 4)
  omega

/-- The inverse of each odd multiplier modulo four equals its own residue. -/
theorem exchange_lane {a p : ℕ} (ha : a=1 ∨ a=3) (ho : p % 2=1) (m : ℕ) :
    (p*m) % 4 = a ↔ m % 4 = (a*p) % 4 := by
  rw [Nat.mul_mod p m 4, Nat.mul_mod a p 4]
  have hm : m % 4=0 ∨ m % 4=1 ∨ m % 4=2 ∨ m % 4=3 := by omega
  rcases ha with rfl | rfl <;> rcases modFour_odd ho with h | h <;>
    rcases hm with k | k | k | k <;> simp only [h,k] <;> decide

private theorem productTerm {a p : ℕ} (ha : a=1 ∨ a=3) (ho : p % 2=1) (m j : ℕ) :
    laneTerm a j (p*m) = p^j * laneTerm ((a*p) % 4) j m := by
  unfold laneTerm
  rw [if_congr (exchange_lane ha ho m) rfl rfl]
  split <;> simp [mul_pow]

/-- Exact unsigned-integer strike used for every moment order j, including counts at j=0. -/
theorem strike {p v a : ℕ} (hp : p.Prime) (ho : p % 2=1) (ha : a=1 ∨ a=3)
    (hv : p*p ≤ v) (j : ℕ) :
    moment (p+1) v a j = moment p v a j - p^j *
      (moment p (v/p) ((a*p) % 4) j - moment p (p-1) ((a*p) % 4) j) := by
  let b := (a*p) % 4
  have hpv : p ≤ v/p := (Nat.le_div_iff_mul_le hp.pos).mpr hv
  have low : kept p (p-1) ⊆ kept p (v/p) := by
    intro n hn
    obtain ⟨h₂, hbound, hs⟩ := mem_kept.mp hn
    exact mem_kept.mpr ⟨h₂, by omega, hs⟩
  have next : kept (p+1) v ⊆ kept p v := by
    intro n hn
    obtain ⟨h₂, hbound, hs⟩ := mem_kept.mp hn
    exact mem_kept.mpr ⟨h₂, hbound, hs.imp_right (by omega)⟩
  have hc := sum_sdiff (f := laneTerm b j) low
  change (∑ n ∈ cofactors p v, laneTerm b j n) + moment p (p-1) b j = moment p (v/p) b j at hc
  have hd : (∑ n ∈ cofactors p v, laneTerm b j n) =
      moment p (v/p) b j - moment p (p-1) b j := by omega
  have hs := sum_sdiff (f := laneTerm a j) next
  rw [removed_eq_map hp, sum_map] at hs
  have hm (m : ℕ) (_hm : m ∈ cofactors p v) :
      laneTerm a j (multiply p hp.pos m) = p^j * laneTerm b j m := productTerm ha ho m j
  rw [sum_congr rfl hm, ← mul_sum, hd] at hs
  change _ + moment (p+1) v a j = moment p v a j at hs
  change _ = _ - p^j * (moment p (v/p) b j - moment p (p-1) b j)
  omega

theorem terminal_moment {p v : ℕ} (h : v < p*p) (a j : ℕ) :
    moment p v a j = primeMoment v a j := by
  rw [moment, terminal h, Nat.primesLE_eq_filter_range, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime <;> simp [laneTerm, hp]

theorem skip_composite {p : ℕ} (hp : ¬p.Prime) (v a j : ℕ) :
    moment (p+1) v a j = moment p v a j := by
  have heq : kept (p+1) v = kept p v := by
    ext n
    rw [mem_kept, mem_kept]
    constructor
    · rintro ⟨h₂, hv, hs⟩
      exact ⟨h₂,hv,hs.imp_right (by omega)⟩
    · rintro ⟨h₂, hv, hs⟩
      refine ⟨h₂,hv,hs.imp_right ?_⟩
      have hne : n.minFac ≠ p := fun h => hp (h ▸ Nat.minFac_prime (by omega : n≠1))
      omega
  simp only [moment, heq]

/-- The count difference at the current odd index detects whether the index is prime. -/
theorem flag {p : ℕ} (hp : 2 ≤ p) :
    moment p p (p % 4) 0 = moment p (p-1) (p % 4) 0 + (if p.Prime then 1 else 0) := by
  have h : p < p*p := by nlinarith
  rw [terminal_moment h, terminal_moment (p:=p) (v:=p-1) (by omega)]
  unfold primeMoment
  rw [show p-1+1=p by omega, sum_range_succ]
  simp

/-- Initialization before the first odd prime, retaining both odd lanes and excluding 1. -/
theorem initial_moment (v j : ℕ) {a : ℕ} (ha : a=1 ∨ a=3) :
    moment 3 v a j = ∑ n ∈ Icc 2 v, laneTerm a j n := by
  unfold moment
  apply sum_subset (filter_subset _ _)
  intro n hn hnout
  by_cases hres : n % 4 = a
  · obtain ⟨h₂,hv⟩ := mem_Icc.mp hn
    have hne : n≠1 := by omega
    have hf₂ := (Nat.minFac_prime hne).two_le
    have hodd : n % 2 = 1 := by
      have h := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)
      rcases ha with rfl | rfl <;> omega
    have hf : 3 ≤ n.minFac := by
      by_contra! h
      have he : n.minFac = 2 := by omega
      have hd := Nat.minFac_dvd n
      rw [he] at hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    exact (hnout (mem_kept.mpr ⟨h₂,hv,Or.inr hf⟩)).elim
  · simp [laneTerm,hres]

#print axioms strike
#print axioms initial_moment
#print axioms terminal_moment
#print axioms flag

end BmorModFour.PrimeMoments
