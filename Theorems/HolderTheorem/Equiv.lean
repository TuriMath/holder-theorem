import Theorems.HolderTheorem.A
import Theorems.HolderTheorem.B

namespace TuriMath.HolderTheorem

/-- The two evaluation points coincide: both send `none ↦ z`, `some k ↦ Γ⁽ᵏ⁾(z)`. -/
theorem point_eq (n : ℕ) (z : ℂ) : A.point n z = B.point Complex.Gamma n z := rfl

/-- A's "vanishes on ℂ∖ℤ_{≤0}" is B's `VanishesOn Γ Domain`. -/
theorem vanishes_iff (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ) :
    (∀ z : ℂ, (∀ m : ℕ, z ≠ -(m : ℂ)) → MvPolynomial.eval (A.point n z) P = 0) ↔
      B.VanishesOn Complex.Gamma B.Domain n P := Iff.rfl

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA n P hv
    by_contra hne
    exact hA n ⟨P, hne, (vanishes_iff n P).2 hv⟩
  · intro hB n ⟨P, hne, hv⟩
    exact hne (hB n P ((vanishes_iff n P).1 hv))

end TuriMath.HolderTheorem
