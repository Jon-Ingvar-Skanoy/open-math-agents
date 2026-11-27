import Mathlib.Data.Nat.Squarefree

/-!
# OEIS A083020

Cino Hilliard conjectured that each number in the defining family is squarefree.
The exponent index starts at zero.

Source: https://oeis.org/A083020
-/

namespace OMA.S_oeis_a083020

theorem main : ∀ n : ℕ, Squarefree (3 ^ (3 ^ n : ℕ) + 2 : ℕ) := by
  sorry

end OMA.S_oeis_a083020
