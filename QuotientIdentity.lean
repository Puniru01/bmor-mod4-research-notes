import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace BmorModFour.Quotient

def residues (a n : ℕ) : Finset ℕ := (Finset.range (n+1)).filter (fun k => k % 4 = a % 4)

def oddMultipliers (n : ℕ) : Finset ℕ := (Finset.range (n+1)).filter (fun m => m % 2 = 1)

noncomputable def psi (a n : ℕ) : ℝ := ∑ d ∈ residues a n, ArithmeticFunction.vonMangoldt d

noncomputable def logSum (a n : ℕ) : ℝ := ∑ k ∈ residues a n, Real.log (k : ℝ)

private theorem mem_residues {k a n : ℕ} : k ∈ residues a n ↔ k ≤ n ∧ k % 4 = a % 4 := by
  simp [residues]

private theorem mem_odd {m n : ℕ} : m ∈ oddMultipliers n ↔ m ≤ n ∧ m % 2 = 1 := by
  simp [oddMultipliers]

private theorem residue_pos {a k : ℕ} (ha : a = 1 ∨ a = 3) (h : k % 4 = a % 4) : 0 < k := by
  rcases ha with rfl | rfl <;> omega

/-- Each odd residue is its own inverse modulo four. -/
private theorem product_residue (a m d : ℕ) (ha : a = 1 ∨ a = 3) :
    (d*m) % 4 = a % 4 ↔ m % 2 = 1 ∧ d % 4 = (a*m) % 4 := by
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hd : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  have htwo : m % 2 = (m % 4) % 2 := (Nat.mod_mod_of_dvd m (by decide : 2 ∣ 4)).symm
  rw [Nat.mul_mod d m 4, Nat.mul_mod a m 4, htwo]
  rcases ha with rfl | rfl <;> rcases hm with hm | hm | hm | hm <;>
    rcases hd with hd | hd | hd | hd <;> simp only [hm, hd] <;> decide

/-- Hyperbola identity for the two reduced residue classes modulo four. -/
theorem logSum_eq_sum_psi (a n : ℕ) (ha : a = 1 ∨ a = 3) :
    logSum a n = ∑ m ∈ oddMultipliers n, psi ((a*m) % 4) (n/m) := by
  classical
  have residues_mod (b N : ℕ) : residues (b % 4) N = residues b N := by
    simp [residues]
  unfold logSum psi
  simp only [residues_mod]
  calc
    _ = ∑ k ∈ residues a n, ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d := by
      exact Finset.sum_congr rfl fun _ _ => ArithmeticFunction.vonMangoldt_sum.symm
    _ = ∑ p ∈ (residues a n).sigma (fun k => k.divisors), ArithmeticFunction.vonMangoldt p.2 :=
      Finset.sum_sigma' _ _ _
    _ = ∑ p ∈ (oddMultipliers n).sigma (fun m => residues (a*m) (n/m)), ArithmeticFunction.vonMangoldt p.2 := by
      refine Finset.sum_bij' (fun p _ => ⟨p.1/p.2, p.2⟩) (fun p _ => ⟨p.2*p.1, p.2⟩) ?_ ?_ ?_ ?_ (by intros; rfl)
      · rintro ⟨k, d⟩ hp
        obtain ⟨hk, hdiv⟩ := Finset.mem_sigma.mp hp
        change k ∈ residues a n at hk
        change d ∈ k.divisors at hdiv
        obtain ⟨hkn, hka⟩ := mem_residues.mp hk
        have hdvd := (Nat.mem_divisors.mp hdiv).1
        have hprod : d*(k/d) = k := by rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]
        have hres := (product_residue a (k/d) d ha).mp (by rw [hprod]; exact hka)
        have hmpos : 0 < k/d := by
          apply Nat.pos_of_ne_zero
          intro hz
          have ho := hres.1
          rw [hz] at ho
          exact (by decide : 0 % 2 ≠ 1) ho
        exact Finset.mem_sigma.mpr ⟨mem_odd.mpr ⟨(Nat.div_le_self k d).trans hkn, hres.1⟩,
          mem_residues.mpr ⟨(Nat.le_div_iff_mul_le hmpos).2 (hprod.trans_le hkn), hres.2⟩⟩
      · rintro ⟨m, d⟩ hp
        obtain ⟨hm, hd⟩ := Finset.mem_sigma.mp hp
        change m ∈ oddMultipliers n at hm
        change d ∈ residues (a*m) (n/m) at hd
        obtain ⟨_, hm_odd⟩ := mem_odd.mp hm
        obtain ⟨hd_le, hd_mod⟩ := mem_residues.mp hd
        have hm_pos : 0 < m := by omega
        have hres := (product_residue a m d ha).mpr ⟨hm_odd, hd_mod⟩
        exact Finset.mem_sigma.mpr ⟨mem_residues.mpr ⟨(Nat.le_div_iff_mul_le hm_pos).1 hd_le, hres⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right d m, (residue_pos ha hres).ne'⟩⟩
      · rintro ⟨k, d⟩ hp
        have hdvd := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).2).1
        change (⟨d*(k/d), d⟩ : Σ _ : ℕ, ℕ) = ⟨k, d⟩
        rw [Nat.mul_comm d, Nat.div_mul_cancel hdvd]
      · rintro ⟨m, d⟩ hp
        obtain ⟨hm, hd⟩ := Finset.mem_sigma.mp hp
        change m ∈ oddMultipliers n at hm
        change d ∈ residues (a*m) (n/m) at hd
        have hres := (product_residue a m d ha).mpr ⟨(mem_odd.mp hm).2, (mem_residues.mp hd).2⟩
        have hdpos : 0 < d := by
          have hpos := residue_pos ha hres
          by_contra! hz
          have hz' : d = 0 := by omega
          simp [hz'] at hpos
        change (⟨(d*m)/d, d⟩ : Σ _ : ℕ, ℕ) = ⟨m, d⟩
        rw [Nat.mul_div_cancel_left m hdpos]
    _ = _ := Finset.sum_sigma _ _ _

/-- Isolating the multiplier one gives a recursion for the frozen prime sum. -/
theorem psi_eq_logSum_sub (a n : ℕ) (ha : a = 1 ∨ a = 3) (hn : 1 ≤ n) :
    psi a n = logSum a n - ∑ m ∈ (oddMultipliers n).erase 1, psi ((a*m) % 4) (n/m) := by
  have hone : 1 ∈ oddMultipliers n := mem_odd.mpr ⟨hn, by decide⟩
  have h := logSum_eq_sum_psi a n ha
  rw [← Finset.sum_erase_add _ _ hone] at h
  have ha4 : a % 4 = a := by rcases ha with rfl | rfl <;> decide
  simpa only [Nat.mul_one, ha4, Nat.div_one, add_sub_cancel_left] using
    congrArg (fun v : ℝ => v - ∑ m ∈ (oddMultipliers n).erase 1, psi ((a*m) % 4) (n/m)) h.symm

theorem quotient_lt (n m : ℕ) (hm : m ∈ (oddMultipliers n).erase 1) : n / m < n := by
  obtain ⟨hm1, hm⟩ := Finset.mem_erase.mp hm
  obtain ⟨hmn, hmod⟩ := mem_odd.mp hm
  exact Nat.div_lt_self (by omega) (by omega)

end BmorModFour.Quotient
