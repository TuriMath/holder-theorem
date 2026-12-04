import Mathlib

/-!
# Hölder's theorem (statement B, Gauss)

Source (Wikipedia, "Hölder's theorem", read 2026-12-04; Hölder, Math. Ann. 28 (1887)):
> For every n∈ℕ₀, there is no non-zero polynomial P∈ℂ[X;Y₀,Y₁,…,Yₙ] such that
> ∀z∈ℂ∖ℤ_{≤0}: P(z;Γ(z),Γ′(z),…,Γ⁽ⁿ⁾(z))=0,
> where Γ is the gamma function.

Line-by-line mapping:
* "For every n∈ℕ₀"                    ↦ `∀ n : ℕ` (Lean's `ℕ` contains 0).
* "P∈ℂ[X;Y₀,…,Yₙ]"                     ↦ `P : MvPolynomial (Option (Fin (n + 1))) ℂ`;
                                          variable `none` is X, variable `some k` is Yₖ (k = 0,…,n).
* "Γ is the gamma function", "Γ⁽ᵏ⁾"     ↦ `Complex.Gamma`, `iteratedDeriv k Complex.Gamma` (complex derivative).
* "P(z;Γ(z),…,Γ⁽ⁿ⁾(z))"                ↦ `MvPolynomial.eval (point z) P`, with `point z none = z`,
                                          `point z (some k) = Γ⁽ᵏ⁾(z)`.
* "∀z∈ℂ∖ℤ_{≤0}"                        ↦ `∀ z : ℂ, (∀ m : ℕ, z ≠ -(m : ℂ)) → …`
                                          (z is none of 0, −1, −2, …).
* "there is no non-zero P such that …" ↦ "(… holds) → P = 0".

The statement is phrased through `VanishesOn f D P` ("P(z; f(z),…,f⁽ⁿ⁾(z)) = 0 on D") so the
sanity section can check the encoding on functions that *do* satisfy an algebraic ODE.
-/

namespace TuriMath.HolderTheorem.B

open MvPolynomial

/-- The evaluation point `(z; f(z), f'(z), …, f⁽ⁿ⁾(z))`: `none ↦ z`, `some k ↦ f⁽ᵏ⁾(z)`. -/
noncomputable def point (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : Option (Fin (n + 1)) → ℂ :=
  fun o => o.elim z (fun k => iteratedDeriv (k : ℕ) f z)

/-- `P(z; f(z), …, f⁽ⁿ⁾(z)) = 0` for every `z ∈ D`. -/
def VanishesOn (f : ℂ → ℂ) (D : Set ℂ) (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ) :
    Prop :=
  ∀ z ∈ D, eval (point f n z) P = 0

/-- `ℂ ∖ ℤ_{≤0}`: complex numbers that are not 0, −1, −2, … -/
def Domain : Set ℂ := {z | ∀ m : ℕ, z ≠ -(m : ℂ)}

/-- **Hölder's theorem.** For every `n`, the only polynomial `P ∈ ℂ[X, Y₀, …, Yₙ]` with
`P(z; Γ(z), Γ'(z), …, Γ⁽ⁿ⁾(z)) = 0` for all `z ∉ {0, −1, −2, …}` is `P = 0`. -/
def Statement : Prop :=
  ∀ n : ℕ, ∀ P : MvPolynomial (Option (Fin (n + 1))) ℂ,
    VanishesOn Complex.Gamma Domain n P → P = 0

/-! ## Sanity section -/

section Sanity

/-- The hypotheses can hold together: `P = 0` vanishes on the domain (any `n`). -/
example (n : ℕ) : VanishesOn Complex.Gamma Domain n 0 := by
  intro z _; simp

/-- The domain is non-empty: `1/2 ∈ ℂ ∖ ℤ_{≤0}`. -/
example : (1 / 2 : ℂ) ∈ Domain := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- Excluded points really are excluded: `-3 ∉ Domain`. -/
example : (-3 : ℂ) ∉ Domain := by
  intro h; exact h 3 (by norm_num)

/-- Concrete case: `Y₀ - 2` vanishes at `z = 3` since `Γ(3) = 2! = 2`, but only at a single
point; the theorem says no non-zero P vanishes on the whole domain. -/
example : eval (point Complex.Gamma 0 3) (X (some 0) - C 2) = 0 := by
  simp only [point, map_sub, eval_X, eval_C, Option.elim]
  simp [iteratedDeriv_zero]

/-- Concrete case: `X·Y₀ - Y₀` at `z = 2` is `2·Γ(2) - Γ(2) = 1`, not 0. -/
example : eval (point Complex.Gamma 0 2) (X none * X (some 0) - X (some 0)) = 1 := by
  simp only [point, map_sub, map_mul, eval_X, Option.elim]
  simp [iteratedDeriv_zero]; norm_num

/-- The encoding is not trivially true: `exp` satisfies `Y₁ - Y₀ = 0` everywhere (`exp' = exp`),
so the analogue of `Statement` for `exp` is false. -/
example : ¬ ∀ n : ℕ, ∀ P : MvPolynomial (Option (Fin (n + 1))) ℂ,
    VanishesOn Complex.exp Set.univ n P → P = 0 := by
  intro h
  have hP := h 1 (X (some 1) - X (some 0)) (by
    intro z _
    simp [point, iteratedDeriv_one, Complex.deriv_exp])
  have h2 := congrArg (eval (fun o => if o = some 1 then (1 : ℂ) else 0)) hP
  simp at h2

/-- The variable `X` really is `z`: `f = id` satisfies `Y₀ - X = 0`. -/
example : ¬ ∀ n : ℕ, ∀ P : MvPolynomial (Option (Fin (n + 1))) ℂ,
    VanishesOn id Set.univ n P → P = 0 := by
  intro h
  have hP := h 0 (X (some 0) - X none) (by intro z _; simp [point])
  have h2 := congrArg (eval (fun o => if o = none then (1 : ℂ) else 0)) hP
  simp at h2

end Sanity

end TuriMath.HolderTheorem.B
