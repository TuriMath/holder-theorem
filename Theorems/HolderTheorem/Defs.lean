import Mathlib

/-!
# Hölder's theorem: shared definitions for the proof

Proof plan (see `Proof.lean`):
* `DRing n = ℂ[X][Z₀,…,Zₙ]` where `Zᵢ` stands for `Γ^(n-i)` (so `Z_n = Γ`).
* `sigmaZ n` is the substitution `X ↦ X+1`, `Zᵢ ↦ X Zᵢ + (n-i) Z_{i+1}` (from `Γ^(k)(z+1) = zΓ^(k)(z) + kΓ^(k-1)(z)`).
* `Rel n P` says `P(z; Γ^(n),…,Γ) = 0` for all `z ∈ U`.
-/

namespace TuriMath.HolderTheorem

/-- `ℂ[X]`. -/
abbrev Pol := Polynomial ℂ

/-- `ℂ ∖ ℤ_{≤0}`. -/
def U : Set ℂ := {z | ∀ m : ℕ, z ≠ -(m : ℂ)}

/-- `ℂ[X][Z₀,…,Zₙ]`; the variable `Zᵢ` stands for `Γ^(n-i)`. -/
abbrev DRing (n : ℕ) := MvPolynomial (Fin (n + 1)) Pol

/-- The substitution `X ↦ X+1`, `Zᵢ ↦ X·Zᵢ + (n-i)·Z_{i+1}` (`Z_{n+1} := 0`). -/
noncomputable def sigmaZ (n : ℕ) : DRing n →+* DRing n :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.compRingHom (Polynomial.X + 1)))
    (fun i => MvPolynomial.C Polynomial.X * MvPolynomial.X i +
      if h : i.val < n then
        MvPolynomial.C (((n - i.val : ℕ) : Pol)) * MvPolynomial.X ⟨i.val + 1, by omega⟩
      else 0)

/-- `P(z; Γ^(n)(z), …, Γ(z)) = 0` for all `z ∈ ℂ ∖ ℤ_{≤0}`. -/
def Rel (n : ℕ) (P : DRing n) : Prop :=
  ∀ z ∈ U, MvPolynomial.eval (fun i : Fin (n + 1) => iteratedDeriv (n - i.val) Complex.Gamma z)
    (MvPolynomial.map (Polynomial.evalRingHom z) P) = 0

/-- From the statement's ring `ℂ[X;Y₀,…,Yₙ]` (`none = X`, `some k = Y_k`) to `DRing n`
(`Y_k ↦ Z_{n-k}`). -/
noncomputable def glue (n : ℕ) : MvPolynomial (Option (Fin (n + 1))) ℂ →ₐ[ℂ] DRing n :=
  MvPolynomial.aeval (fun o => o.elim (MvPolynomial.C Polynomial.X)
    (fun k => MvPolynomial.X (Fin.rev k)))

/-- The shift `ψ^(i)(z+1) - ψ^(i)(z) = (-1)^i i! / z^(i+1)`. -/
noncomputable def aShift (i : ℕ) (z : ℂ) : ℂ := (-1) ^ i * (i.factorial : ℂ) / z ^ (i + 1)

/-- Translation `V_i ↦ V_i + a_i` on `ℂ[V₀,V₁,…]`. -/
noncomputable def tauA (a : ℕ → ℂ) : MvPolynomial ℕ ℂ →+* MvPolynomial ℕ ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (a i))

/-- Translation by `a_i = aShift i z`. -/
noncomputable def tau (z : ℂ) : MvPolynomial ℕ ℂ →+* MvPolynomial ℕ ℂ := tauA (fun i => aShift i z)

/-- Polynomials `W_k(V₀,…,V_{k-1}) = Γ^(k)/Γ` in terms of `V_i = ψ^(i)`:
`W₀ = 1`, `W_{k+1} = ∑_{i ≤ k} C(k,i) V_i W_{k-i}`. -/
noncomputable def Wpoly : ℕ → MvPolynomial ℕ ℂ
  | 0 => 1
  | k + 1 => ∑ i : Fin (k + 1), (Nat.choose k i : MvPolynomial ℕ ℂ) * MvPolynomial.X (i : ℕ) *
      Wpoly (k - i)
termination_by k => k
decreasing_by omega

end TuriMath.HolderTheorem
