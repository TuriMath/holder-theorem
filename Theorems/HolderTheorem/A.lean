import Mathlib

/-!
# Hölder's theorem: statement A (Noether)

Source (issue TuriMath/holder-theorem#1, quoting Wikipedia, "Hölder's theorem"):

> For every n∈ℕ₀, there is no non-zero polynomial P∈ℂ[X;Y₀,Y₁,…,Yₙ] such that
> ∀z∈ℂ∖ℤ_{≤0}: P(z;Γ(z),Γ′(z),…,Γ⁽ⁿ⁾(z))=0,
> where Γ is the gamma function.

Original: O. Hölder, Math. Ann. 28 (1887) 1–13.
-/

namespace TuriMath.HolderTheorem.A

open MvPolynomial

/-- The value assigned to each variable of `ℂ[X; Y₀, …, Yₙ]` at the point `z`:
`none` is `X` and gets `z`; `some k` is `Y_k` and gets `Γ⁽ᵏ⁾(z)`. -/
noncomputable def point (n : ℕ) (z : ℂ) : Option (Fin (n + 1)) → ℂ :=
  fun i => i.elim z (fun k => iteratedDeriv (k : ℕ) Complex.Gamma z)

/-- **Hölder's theorem.** Mapping from the source, one line each:
* "For every n∈ℕ₀"                → `∀ n : ℕ` (Lean's `ℕ` contains 0, as ℕ₀ does).
* "there is no non-zero polynomial" → `¬ ∃ P, P ≠ 0 ∧ …`.
* "P∈ℂ[X;Y₀,…,Yₙ]"                → `P : MvPolynomial (Option (Fin (n + 1))) ℂ`: commuting variables over ℂ,
                                     `none` ↦ `X`, `some k` ↦ `Y_k` for `k = 0, …, n` (n + 2 variables).
* "∀z∈ℂ∖ℤ_{≤0}"                   → `∀ z : ℂ, (∀ m : ℕ, z ≠ -(m : ℂ)) → …` (z is none of 0, −1, −2, …).
* "P(z;Γ(z),Γ′(z),…,Γ⁽ⁿ⁾(z))=0"   → `eval (point n z) P = 0`, with `X := z`, `Y_k := iteratedDeriv k Γ z`.
* "Γ is the gamma function"        → `Complex.Gamma`, the complex gamma function; `Γ⁽ᵏ⁾` is its k-th complex
                                     derivative (`iteratedDeriv k`). Γ is holomorphic on the open set
                                     ℂ∖ℤ_{≤0}, so there `iteratedDeriv` is the true k-th derivative; Mathlib's
                                     junk values of Γ at the poles never enter. -/
def Statement : Prop :=
  ∀ n : ℕ, ¬ ∃ P : MvPolynomial (Option (Fin (n + 1))) ℂ,
    P ≠ 0 ∧ ∀ z : ℂ, (∀ m : ℕ, z ≠ -(m : ℂ)) → eval (point n z) P = 0

/-! ## Sanity section

The statement is a negation of `∃ P, P ≠ 0 ∧ (P vanishes on the domain)`. Its hypotheses can't all hold at once
for Γ (that is the theorem), so instead we check each part is meaningful on its own. -/

/-- The domain ℂ∖ℤ_{≤0} is non-empty: `z = 1` is in it. -/
example : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by
  intro m h
  have h' : ((m : ℂ) + 1) = 0 := by linear_combination h
  exact_mod_cast (Nat.succ_ne_zero m) (by exact_mod_cast h')

/-- Non-zero polynomials exist in `ℂ[X; Y₀]` (`n = 0`): `X ≠ 0`. -/
example : (X none : MvPolynomial (Option (Fin 1)) ℂ) ≠ 0 := X_ne_zero _

/-- `Y_k` really evaluates to `Γ⁽ᵏ⁾(z)`, and a non-zero `P` can vanish at a point of the domain:
`P = Y₀ − 1` vanishes at `z = 1` because `Γ(1) = 1`. Only vanishing at *every* point is excluded. -/
example : (X (some 0) - 1 : MvPolynomial (Option (Fin 1)) ℂ) ≠ 0 ∧
    eval (point 0 1) (X (some 0) - 1) = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg (eval (fun _ => (0 : ℂ))) h
    simp at this
  · simp [point, Complex.Gamma_one]

/-- The same statement with `exp` in place of Γ is false: `P = Y₁ − Y₀` (`n = 1`) is non-zero and vanishes
everywhere, since `exp′ = exp`. So the form of `Statement` does not hold vacuously; it is a fact about Γ. -/
example : ∃ P : MvPolynomial (Option (Fin 2)) ℂ, P ≠ 0 ∧ ∀ z : ℂ, (∀ m : ℕ, z ≠ -(m : ℂ)) →
    eval (fun i : Option (Fin 2) => i.elim z (fun k => iteratedDeriv (k : ℕ) Complex.exp z)) P = 0 := by
  refine ⟨X (some 1) - X (some 0), fun h => ?_, fun z _ => ?_⟩
  · have := congrArg (eval (fun i : Option (Fin 2) => if i = some 1 then (1 : ℂ) else 0)) h
    simp at this
  · simp [iteratedDeriv_one, Complex.deriv_exp]

end TuriMath.HolderTheorem.A
