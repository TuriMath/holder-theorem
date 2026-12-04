import Theorems.HolderTheorem.Defs

namespace TuriMath.HolderTheorem

/-- `Γ^(k)(z+1) = z Γ^(k)(z) + k Γ^(k-1)(z)` for `z ∈ ℂ ∖ ℤ_{≤0}`. -/
theorem Gamma_deriv_shift (k : ℕ) (z : ℂ) (hz : z ∈ U) :
    iteratedDeriv k Complex.Gamma (z + 1) =
      z * iteratedDeriv k Complex.Gamma z + k * iteratedDeriv (k - 1) Complex.Gamma z := by
  sorry

theorem Rel_sub (n : ℕ) (P Q : DRing n) (hP : Rel n P) (hQ : Rel n Q) : Rel n (P - Q) := by
  sorry

theorem Rel_mul (n : ℕ) (f : Pol) (P : DRing n) (hP : Rel n P) : Rel n (MvPolynomial.C f * P) := by
  sorry

theorem Rel_sigma (n : ℕ) (P : DRing n) (hP : Rel n P) : Rel n (sigmaZ n P) := by
  sorry

/-- The glue map is injective on nonzero elements and transports the vanishing hypothesis. -/
theorem glue_ne_zero (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ) (hP : P ≠ 0) :
    glue n P ≠ 0 := by
  sorry

theorem glue_Rel (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (hv : ∀ z : ℂ, (∀ m : ℕ, z ≠ -(m : ℂ)) →
      MvPolynomial.eval (fun i : Option (Fin (n + 1)) =>
        i.elim z (fun k => iteratedDeriv (k : ℕ) Complex.Gamma z)) P = 0) :
    Rel n (glue n P) := by
  sorry

/-- Final contradiction: no nonzero `κ c Z_n^d` is a relation. -/
theorem not_Rel_monomial (n : ℕ) (c : Pol) (hc : c ≠ 0) (d : ℕ) (κ : ℂ) (hκ : κ ≠ 0) :
    ¬ Rel n (MvPolynomial.C (Polynomial.C κ * c) * MvPolynomial.X (Fin.last n) ^ d) := by
  sorry

end TuriMath.HolderTheorem
