import Theorems.HolderTheorem.LemmaM
import Theorems.HolderTheorem.Wpoly

namespace TuriMath.HolderTheorem

/-- Invariant elements of `ℂ[X][Z₀,…,Zₙ]` under `σ` (up to `c`, `X^d`) are `κ c Z_n^d`. -/
theorem S2 (n : ℕ) (c : Pol) (hc : c ≠ 0) (d : ℕ) (P : DRing n) (hP : P ≠ 0)
    (h : MvPolynomial.C c * sigmaZ n P =
      MvPolynomial.C (Polynomial.X ^ d * c.comp (Polynomial.X + 1)) * P) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      P = MvPolynomial.C (Polynomial.C κ * c) * MvPolynomial.X (Fin.last n) ^ d := by
  sorry

end TuriMath.HolderTheorem
