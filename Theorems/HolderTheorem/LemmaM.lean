import Theorems.HolderTheorem.PolyDiff
import Theorems.HolderTheorem.Transl

namespace TuriMath.HolderTheorem

/-- Main algebraic lemma: a polynomial in `V₀,V₁,…` over `ℂ[X]` that is, up to the factors, invariant under
`X ↦ X+1, V_i ↦ V_i + a_i(X)` is a constant multiple of `c`, and `j = d`. -/
theorem lemmaM (c : Pol) (hc : c ≠ 0) (j d : ℕ) (Φ : MvPolynomial ℕ Pol) (hΦ : Φ ≠ 0)
    (h : ∀ z : ℂ, z ≠ 0 →
      MvPolynomial.C (c.eval z * z ^ j) *
          tau z (MvPolynomial.map (Polynomial.evalRingHom (z + 1)) Φ) =
        MvPolynomial.C (z ^ d * c.eval (z + 1)) *
          MvPolynomial.map (Polynomial.evalRingHom z) Φ) :
    j = d ∧ ∃ κ : ℂ, Φ = MvPolynomial.C (Polynomial.C κ * c) := by
  sorry

end TuriMath.HolderTheorem
