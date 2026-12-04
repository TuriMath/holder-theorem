import Theorems.HolderTheorem.Defs

namespace TuriMath.HolderTheorem

/-- Top-degree coefficients are invariant under translation. -/
theorem coeff_tauA_top (a : ℕ → ℂ) (Q : MvPolynomial ℕ ℂ) (e : ℕ) (hQ : Q.totalDegree ≤ e)
    (γ : ℕ →₀ ℕ) (hγ : γ.degree = e) : (tauA a Q).coeff γ = Q.coeff γ := by
  sorry

/-- Next-to-top coefficients pick up `∑ (γ'_i+1) a_i coeff(γ'+e_i)`. -/
theorem coeff_tauA_next (a : ℕ → ℂ) (Q : MvPolynomial ℕ ℂ) (e N : ℕ) (hQ : Q.totalDegree ≤ e)
    (hN : ∀ i ∈ Q.vars, i < N) (γ : ℕ →₀ ℕ) (hγ : γ.degree + 1 = e) :
    (tauA a Q).coeff γ = Q.coeff γ +
      ∑ i ∈ Finset.range N, ((γ i : ℂ) + 1) * a i * Q.coeff (γ + Finsupp.single i 1) := by
  sorry

end TuriMath.HolderTheorem
