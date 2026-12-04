import Theorems.HolderTheorem.Defs

namespace TuriMath.HolderTheorem

theorem Wpoly_zero : Wpoly 0 = 1 := by
  sorry

/-- `W_k(V + a(z)) = W_k(V) + (k/z) W_{k-1}(V)`. -/
theorem Wpoly_tau (z : ℂ) (hz : z ≠ 0) (k : ℕ) :
    tau z (Wpoly k) = Wpoly k + MvPolynomial.C ((k : ℂ) / z) * Wpoly (k - 1) := by
  sorry

/-- `W` is triangular: `W_k` only involves `V_0,…,V_{k-1}`. -/
theorem Wpoly_vars (k : ℕ) : (Wpoly k).vars ⊆ Finset.range k := by
  sorry

/-- The map `V ↦ (W_1(V),…,W_N(V))` is onto. -/
theorem Wpoly_surj (N : ℕ) (w : ℕ → ℂ) :
    ∃ v : ℕ → ℂ, ∀ k, 1 ≤ k → k ≤ N → MvPolynomial.eval v (Wpoly k) = w k := by
  sorry

end TuriMath.HolderTheorem
