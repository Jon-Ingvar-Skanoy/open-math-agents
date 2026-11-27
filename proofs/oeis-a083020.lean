import OMAStatements.S_oeis_a083020
import Mathlib.Data.Nat.ModEq

/-! The square of 31 divides the term at index 18 and at every index 60 steps later. -/

theorem OMA.repeating_factor (k : ℕ) :
    31 * 31 ∣ (3 : ℕ) ^ (3 ^ (18 + 60 * k) : ℕ) + 2 := by
  have cycle (j : ℕ) : (3 : ℕ) ^ (18 + 60 * j) ≡ 159 [MOD 930] := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 18 + 60 * (j + 1) = (18 + 60 * j) + 60 by omega, pow_add]
      exact (ih.mul_right (3 ^ 60)).trans (by decide)
  let e : ℕ := 3 ^ (18 + 60 * k)
  have hresidue : e % 930 = 159 := cycle k
  have hexp : e = 930 * (e / 930) + 159 := by
    have := Nat.mod_add_div e 930
    omega
  have hblock : (3 : ℕ) ^ 30 ≡ 528 [MOD 961] := by decide
  have hperiod : (3 : ℕ) ^ 930 ≡ 1 [MOD 961] := by
    rw [show 930 = 30 * 31 by decide, pow_mul]
    exact (hblock.pow 31).trans (by decide)
  have hres : (3 : ℕ) ^ e ≡ 3 ^ 159 [MOD 961] := by
    rw [hexp, pow_add, pow_mul]
    simpa only [one_pow, one_mul] using (hperiod.pow (e / 930)).mul_right (3 ^ 159)
  exact Nat.modEq_zero_iff_dvd.mp ((hres.add_right 2).trans (by decide))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a083020.main) := by
  intro hall
  have hunit : IsUnit (31 : ℕ) := hall (18 + 60 * 0) 31 (OMA.repeating_factor 0)
  exact (by decide : (31 : ℕ) ≠ 1) (Nat.isUnit_iff.mp hunit)
