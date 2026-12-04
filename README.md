# Hölder's theorem

For every `n : ℕ`, there is no non-zero polynomial `P ∈ ℂ[X; Y₀, …, Yₙ]` (in `n + 2` commuting variables) such that `P(z; Γ(z), Γ′(z), …, Γ⁽ⁿ⁾(z)) = 0` for every `z ∈ ℂ ∖ ℤ_{≤0}`, where `Γ` is `Complex.Gamma` and `Γ⁽ᵏ⁾` is its `k`-th complex derivative. In other words, the gamma function satisfies no algebraic differential equation.

**Source:** Wikipedia, "Hölder's theorem"; O. Hölder, *Math. Ann.* 28 (1887) 1–13.
**Status:** verified, Tier 3.

## What is checked

`Theorems/HolderTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

This is not Hölder's original descent on `ψ = Γ′/Γ` carried out directly. **(S1)** Take a lex-minimal relation for `Γ` in `ℂ[X][Z]`; the shift `z ↦ z + 1` maps it to a multiple of itself up to a polynomial factor `c(X)` (an eigenvector up to `c(X)`). **(S2)** Substitute `Γ⁽ᵏ⁾ = Γ · W_k(ψ, ψ′, …)` and compare the top two degrees in the `ψ`-variables (`LemmaM`). `PolyDiff` shows that no rational function telescopes the shifts of `ψ⁽ʲ⁾`. The only facts about `Γ` used are `Γ⁽ᵏ⁾(z+1) = z Γ⁽ᵏ⁾(z) + k Γ⁽ᵏ⁻¹⁾(z)` and that `Γ` has no zeros.

Main Mathlib lemmas: `Complex.Gamma_add_one`, `Complex.Gamma_ne_zero`, `Complex.differentiableAt_Gamma`, `iteratedDeriv_succ`, `MonomialOrder.lex`, `MonomialOrder.degree_mul`, `MonomialOrder.degree_add_of_lt`, `MvPolynomial.funext`, `Polynomial.eq_of_infinite_eval_eq`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
