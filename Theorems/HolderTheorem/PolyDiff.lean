import Theorems.HolderTheorem.Defs

namespace TuriMath.HolderTheorem

open Polynomial

/-- (a') A rational function `g/c` with `(g/c)(X+1) = (g/c)(X)` is constant. -/
theorem periodic_poly (c g : Pol) (hc : c ≠ 0)
    (h : c * g.comp (X + 1) = c.comp (X + 1) * g) : ∃ κ : ℂ, g = Polynomial.C κ * c := by
  sorry

/-- (c') degree comparison. -/
theorem shift_degree_eq (c g : Pol) (hc : c ≠ 0) (hg : g ≠ 0) (j d : ℕ)
    (h : c * X ^ j * g.comp (X + 1) = X ^ d * c.comp (X + 1) * g) : j = d := by
  sorry

/-- (b') No rational function `g/c` has `(g/c)(z+1) - (g/c)(z) = -∑ κ_i a_i(z)` unless all `κ_i = 0`. -/
theorem no_rational_telescope (N : ℕ) (κ : ℕ → ℂ) (c g : Pol) (hc : c ≠ 0)
    (h : ∀ z : ℂ, z ≠ 0 → c.eval z * g.eval (z + 1) +
        c.eval z * c.eval (z + 1) * ∑ i ∈ Finset.range N, κ i * aShift i z =
        c.eval (z + 1) * g.eval z) :
    ∀ i < N, κ i = 0 := by
  sorry

end TuriMath.HolderTheorem
