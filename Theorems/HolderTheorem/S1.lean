import Theorems.HolderTheorem.Defs

namespace TuriMath.HolderTheorem

/-- Descent: a nonzero element of lex-minimal leading monomial in a `σ`-stable "relation module" is an
eigenvector of `σ` up to a polynomial factor `c`. -/
theorem S1 (n : ℕ) (R : DRing n → Prop)
    (hsub : ∀ P Q, R P → R Q → R (P - Q))
    (hmul : ∀ (f : Pol) P, R P → R (MvPolynomial.C f * P))
    (hσ : ∀ P, R P → R (sigmaZ n P)) (hne : ∃ P, P ≠ 0 ∧ R P) :
    ∃ P, P ≠ 0 ∧ R P ∧ ∃ c : Pol, c ≠ 0 ∧ ∃ d : ℕ,
      MvPolynomial.C c * sigmaZ n P =
        MvPolynomial.C (Polynomial.X ^ d * c.comp (Polynomial.X + 1)) * P := by
  sorry

end TuriMath.HolderTheorem
