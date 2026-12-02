module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic.Linarith

/-! Finite-set semantics of the weighted quotient sieve. The cutoff is the
first factor not yet processed. Every prime survives every cutoff. -/

namespace MertensWindow.QuotientSieve

open Finset

@[expose] public section

def kept (p v : ℕ) : Finset ℕ :=
  (Icc 2 v).filter fun n => n.Prime ∨ p ≤ n.minFac

theorem mem_kept {p v n : ℕ} :
    n ∈ kept p v ↔ 2 ≤ n ∧ n ≤ v ∧ (n.Prime ∨ p ≤ n.minFac) := by
  simp [kept, and_assoc]

def count (p v : ℕ) : ℕ := (kept p v).card

noncomputable def weight (p v : ℕ) : ℝ :=
  ∑ n ∈ kept p v, Real.log n

private theorem kept_mono {a b : ℕ} (p : ℕ) (hab : a ≤ b) :
    kept p a ⊆ kept p b := by
  intro m hm
  obtain ⟨h₂, ha, hs⟩ := mem_kept.mp hm
  exact mem_kept.mpr ⟨h₂, ha.trans hab, hs⟩

private theorem next_subset (p v : ℕ) : kept (p+1) v ⊆ kept p v := by
  intro m hm
  obtain ⟨h₂, hv, hs⟩ := mem_kept.mp hm
  exact mem_kept.mpr ⟨h₂, hv, hs.imp_right (by omega)⟩

/-- The cofactor interval for the prime p at upper bound v. -/
def cofactors (p v : ℕ) : Finset ℕ := kept p (v/p) \ kept p (p-1)

theorem mem_cofactors {p v m : ℕ} (hp : p.Prime) :
    m ∈ cofactors p v ↔ p ≤ m ∧ m ≤ v/p ∧ p ≤ m.minFac := by
  have hp₂ := hp.two_le
  simp only [cofactors, mem_sdiff, mem_kept]
  constructor
  · rintro ⟨⟨h₂, hv, hs⟩, hlow⟩
    have hm : p ≤ m := by
      by_contra! h
      exact hlow ⟨h₂, by omega, hs⟩
    exact ⟨hm, hv, hs.elim (fun h => by simpa only [h.minFac_eq] using hm) id⟩
  · rintro ⟨hm, hv, hs⟩
    exact ⟨⟨hp₂.trans hm, hv, Or.inr hs⟩, fun h => by omega⟩

def multiply (p : ℕ) (hp : 0 < p) : ℕ ↪ ℕ :=
  ⟨fun m => p*m, fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h⟩

private theorem minFac_product {p m : ℕ} (hp : p.Prime) (hm : p ≤ m)
    (hrough : p ≤ m.minFac) : (p*m).minFac = p := by
  have hp₂ := hp.two_le
  have hprod : 2 ≤ p*m := by
    calc
      2 ≤ p := hp₂
      _ = p*1 := (Nat.mul_one _).symm
      _ ≤ p*m := Nat.mul_le_mul_left _ (by omega)
  apply le_antisymm (Nat.minFac_le_of_dvd hp₂ ⟨m, rfl⟩)
  apply (Nat.le_minFac.mpr ?_).resolve_left (by omega)
  intro q hq hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases (Nat.dvd_prime hp).mp h with he | he
    · exact (hq.ne_one he).elim
    · exact he.ge
  · exact hrough.trans (Nat.minFac_le_of_dvd hq.two_le h)

/-- Each removed n has the unique representation p*m with rough cofactor
m in [p, floor(v/p)]. This identifies entire finite sets, including endpoints. -/
theorem removed_eq_map {p v : ℕ} (hp : p.Prime) :
    kept p v \ kept (p+1) v = (cofactors p v).map (multiply p hp.pos) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hold, hnew⟩ := mem_sdiff.mp hn
    obtain ⟨h₂, hv, hs⟩ := mem_kept.mp hold
    have hncomp : ¬n.Prime := fun h => hnew (mem_kept.mpr ⟨h₂, hv, Or.inl h⟩)
    have hfac : n.minFac = p := by
      have ha := hs.resolve_left hncomp
      have hb : ¬p+1 ≤ n.minFac := fun h => hnew (mem_kept.mpr ⟨h₂, hv, Or.inr h⟩)
      omega
    obtain ⟨m, rfl⟩ : p ∣ n := by simpa only [hfac] using Nat.minFac_dvd n
    have hm : p ≤ m := by
      have h := Nat.minFac_le_div (n := p*m) (by omega) hncomp
      simpa only [hfac, Nat.mul_div_cancel_left _ hp.pos] using h
    have hm₂ := hp.two_le.trans hm
    have hd : m.minFac ∣ p*m := (Nat.minFac_dvd m).trans ⟨p, Nat.mul_comm p m⟩
    have hrough : p ≤ m.minFac := by
      rw [← hfac]
      exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hd
    have hmV : m ≤ v/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using hv)
    exact mem_map.mpr ⟨m, (mem_cofactors hp).mpr ⟨hm, hmV, hrough⟩, rfl⟩
  · intro hn
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
    change p*m ∈ kept p v \ kept (p+1) v
    obtain ⟨hm, hv, hrough⟩ := (mem_cofactors hp).mp hm
    have hm₂ := hp.two_le.trans hm
    have hfac := minFac_product hp hm hrough
    have hprod : 2 ≤ p*m :=
      hp.two_le.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (show 1 ≤ m by omega))
    have hncomp := Nat.not_prime_mul hp.ne_one (show m ≠ 1 by omega)
    have hv' : p*m ≤ v := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hv
    apply mem_sdiff.mpr
    refine ⟨mem_kept.mpr ⟨hprod, hv', Or.inr hfac.ge⟩, ?_⟩
    intro h
    have h' := (mem_kept.mp h).2.2.resolve_left hncomp
    omega

/-- The two subtractions in the C update, expressed using exact finite
cardinalities and real logarithm weights. -/
theorem sieve_step {p v : ℕ} (hp : p.Prime) (hv : p*p ≤ v) :
    count (p+1) v = count p v - (count p (v/p) - count p (p-1)) ∧
    weight (p+1) v = weight p v - weight p (v/p) + weight p (p-1)
      - ((count p (v/p) - count p (p-1) : ℕ) : ℝ) * Real.log p := by
  have hpV : p ≤ v/p := (Nat.le_div_iff_mul_le hp.pos).mpr hv
  have hsub := kept_mono p (show p-1 ≤ v/p by omega)
  have hcut := next_subset p v
  have hd : (cofactors p v).card = count p (v/p) - count p (p-1) :=
    card_sdiff_of_subset hsub
  have hcrem := congrArg Finset.card (removed_eq_map (v := v) hp)
  rw [card_map, hd, card_sdiff_of_subset hcut] at hcrem
  change count p v - count (p+1) v = _ at hcrem
  have hcsub : count (p+1) v ≤ count p v := card_le_card hcut
  refine ⟨by omega, ?_⟩
  let f : ℕ → ℝ := fun n => Real.log n
  have hsubsum : ∑ m ∈ cofactors p v, f m = weight p (v/p) - weight p (p-1) :=
    sum_sdiff_eq_sub hsub
  have hrem := sum_sdiff (f := f) hcut
  rw [removed_eq_map hp, sum_map] at hrem
  have hlog (m) (hm : m ∈ cofactors p v) :
      f ((multiply p hp.pos) m) = Real.log p + f m := by
    obtain ⟨hpm, _, _⟩ := (mem_cofactors hp).mp hm
    have hmpos := hp.pos.trans_le hpm
    change Real.log ((p*m : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (m : ℝ)
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hmpos.ne')]
  rw [sum_congr rfl hlog, sum_add_distrib, sum_const, nsmul_eq_mul, hd, hsubsum] at hrem
  change _ + weight (p+1) v = weight p v at hrem
  linarith only [hrem]

theorem terminal {p v : ℕ} (h : v < p*p) :
    kept p v = Nat.primesLE v := by
  ext n
  rw [mem_kept, Nat.mem_primesLE]
  constructor
  · rintro ⟨h₂, hv, hn⟩
    have hnprime : n.Prime := by
      by_contra hncomp
      have hrough := hn.resolve_left hncomp
      have hsq : n.minFac*n.minFac ≤ n := by
        simpa only [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hncomp
      have := (Nat.mul_le_mul hrough hrough).trans (hsq.trans hv)
      omega
    exact ⟨hv, hnprime⟩
  · rintro ⟨hv, hn⟩
    exact ⟨hn.two_le, hv, Or.inl hn⟩

/-- Once p² exceeds v, the exact arrays give both inclusive prime functions. -/
theorem terminal_values {p v : ℕ} (h : v < p*p) :
    count p v = Nat.primeCounting v ∧ weight p v = Chebyshev.theta v := by
  exact ⟨by rw [count, terminal h, Nat.primesLE_card_eq_primeCounting],
    by rw [weight, terminal h, Chebyshev.theta_eq_sum_primesLE_log]⟩

theorem initial (v : ℕ) :
    count 2 v = v-1 ∧ weight 2 v = Real.log (v.factorial : ℝ) := by
  have heq : kept 2 v = Icc 2 v := by
    ext n
    simp only [mem_kept, mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h =>
      ⟨h.1,h.2,Or.inr (Nat.minFac_prime (show n ≠ 1 by omega)).two_le⟩⟩
  unfold count weight
  rw [heq, Nat.card_Icc]
  refine ⟨by omega, ?_⟩
  rw [← Real.sum_log_eq_log_factorial]
  apply sum_subset
  · intro n hn
    rw [mem_Icc] at hn
    exact mem_Ioc.mpr ⟨by omega, hn.2⟩
  · intro n hn hnot
    rw [mem_Ioc] at hn
    rw [mem_Icc] at hnot
    have : n = 1 := by omega
    simp [this]

#print axioms sieve_step
#print axioms terminal_values
#print axioms initial

end
end MertensWindow.QuotientSieve
