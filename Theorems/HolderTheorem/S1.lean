import Theorems.HolderTheorem.Defs

namespace TuriMath.HolderTheorem
open MonomialOrder

noncomputable abbrev lx (n : ℕ) : MonomialOrder (Fin (n+1)) := MonomialOrder.lex

def Good (n : ℕ) (P : DRing n) : Prop :=
  P ≠ 0 → sigmaZ n P ≠ 0 ∧ (lx n).degree (sigmaZ n P) = (lx n).degree P ∧
    (lx n).leadingCoeff (sigmaZ n P) =
      ((lx n).leadingCoeff P).comp (Polynomial.X + 1) * Polynomial.X ^ ((lx n).degree P).degree

lemma sigmaZ_C (n : ℕ) (f : Pol) :
    sigmaZ n (MvPolynomial.C f) = MvPolynomial.C (f.comp (Polynomial.X + 1)) := by
  simp [sigmaZ]

lemma Good_mul (n : ℕ) {P Q : DRing n} (hP : Good n P) (hQ : Good n Q) : Good n (P * Q) := by
  intro h
  have hP0 : P ≠ 0 := left_ne_zero_of_mul h
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨a1, a2, a3⟩ := hP hP0
  obtain ⟨b1, b2, b3⟩ := hQ hQ0
  rw [map_mul]
  refine ⟨mul_ne_zero a1 b1, ?_, ?_⟩
  · rw [MonomialOrder.degree_mul a1 b1, MonomialOrder.degree_mul hP0 hQ0, a2, b2]
  · rw [MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_mul, a3, b3,
      MonomialOrder.degree_mul hP0 hQ0, map_add, Polynomial.mul_comp, pow_add]
    ring

lemma Good_C (n : ℕ) (f : Pol) : Good n (MvPolynomial.C f) := by
  intro h
  have hf : f ≠ 0 := by rintro rfl; simp at h
  have hc : f.comp (Polynomial.X + 1) ≠ 0 := by
    intro h0
    rw [Polynomial.comp_eq_zero_iff] at h0
    rcases h0 with h0 | ⟨_, h0⟩
    · exact hf h0
    · have := congrArg Polynomial.natDegree h0
      simp at this
  rw [sigmaZ_C]
  refine ⟨?_, ?_, ?_⟩
  · simpa using hc
  · simp [MonomialOrder.degree_C]
  · simp [MonomialOrder.degree_C, MonomialOrder.leadingCoeff_C]

lemma Good_X (n : ℕ) (i : Fin (n+1)) : Good n (MvPolynomial.X i) := by
  intro _
  have hs : sigmaZ n (MvPolynomial.X i) = MvPolynomial.C Polynomial.X * MvPolynomial.X i +
      if h : i.val < n then
        MvPolynomial.C (((n - i.val : ℕ) : Pol)) * MvPolynomial.X ⟨i.val + 1, by omega⟩
      else 0 := by simp [sigmaZ]
  have h1 : (lx n).degree (MvPolynomial.C Polynomial.X * MvPolynomial.X i : DRing n) =
      Finsupp.single i 1 := by
    rw [MonomialOrder.degree_mul (by simp) (by simp)]
    simp [MonomialOrder.degree_C, MonomialOrder.degree_X]
  have h2 : (lx n).leadingCoeff (MvPolynomial.C Polynomial.X * MvPolynomial.X i : DRing n) =
      Polynomial.X := by
    simp [MonomialOrder.leadingCoeff_C]
  have h3 : (lx n).degree (if h : i.val < n then
        MvPolynomial.C (((n - i.val : ℕ) : Pol)) * MvPolynomial.X ⟨i.val + 1, by omega⟩
      else (0 : DRing n)) ≺[lx n] Finsupp.single i 1 := by
    split_ifs with h
    · have : MvPolynomial.C (((n - i.val : ℕ) : Pol)) * MvPolynomial.X (⟨i.val + 1, by omega⟩ : Fin (n+1))
          = MvPolynomial.monomial (Finsupp.single (⟨i.val + 1, by omega⟩ : Fin (n+1)) 1)
            (((n - i.val : ℕ) : Pol)) := by
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial]; simp
      rw [this]
      refine lt_of_le_of_lt (MonomialOrder.degree_monomial_le _) ?_
      rw [MonomialOrder.lex_lt_iff]
      exact Finsupp.Lex.single_lt_iff.2 (by simp [Fin.lt_def])
    · simp [MonomialOrder.toSyn_lt_iff_ne_zero]
  have hX : (MvPolynomial.X i : DRing n) ≠ 0 := MvPolynomial.X_ne_zero i
  rw [hs]
  refine ⟨?_, ?_, ?_⟩
  · apply MonomialOrder.ne_zero_of_degree_ne_zero
    rw [MonomialOrder.degree_add_of_lt (by rwa [h1]), h1]
    simp
  · rw [MonomialOrder.degree_add_of_lt (by rwa [h1]), h1, MonomialOrder.degree_X]
  · rw [MonomialOrder.leadingCoeff_add_of_lt (by rwa [h1]), h2, MonomialOrder.degree_X]
    simp

lemma Good_pow (n : ℕ) {P : DRing n} (hP : Good n P) (k : ℕ) : Good n (P ^ k) := by
  induction k with
  | zero => simpa using Good_C n 1
  | succ k ih => rw [pow_succ]; exact Good_mul n ih hP

lemma Good_monomial (n : ℕ) (f : Pol) (α : Fin (n+1) →₀ ℕ) :
    Good n (MvPolynomial.monomial α f) := by
  induction α using Finsupp.induction with
  | zero => simpa using Good_C n f
  | single_add i e s _ _ ih =>
    rw [MvPolynomial.monomial_single_add]
    exact Good_mul n (Good_pow n (Good_X n i) e) ih

lemma Good_all (n : ℕ) (P : DRing n) : Good n P := by
  induction hd : (lx n).toSyn ((lx n).degree P) using WellFoundedLT.induction generalizing P
    with | _ d ih =>
  by_cases h0 : P = 0
  · intro h; exact absurd h0 h
  have hT : P = (lx n).leadingTerm P + (P - (lx n).leadingTerm P) := by ring
  have hTg : Good n ((lx n).leadingTerm P) := Good_monomial n _ _
  by_cases h1 : P - (lx n).leadingTerm P = 0
  · rw [sub_eq_zero] at h1
    rw [h1]; exact hTg
  have hlt : (lx n).degree (P - (lx n).leadingTerm P) ≺[lx n] (lx n).degree P := by
    apply (lx n).degree_sub_leadingTerm_lt_degree
    intro h2
    apply h1
    rw [sub_eq_zero]
    nth_rewrite 1 [(lx n).eq_C_of_degree_eq_zero h2]
    rw [MonomialOrder.leadingTerm, h2, MvPolynomial.C_apply]
  have hg := ih _ (hd ▸ hlt) (P - (lx n).leadingTerm P) rfl
  have hTne : (lx n).leadingTerm P ≠ 0 := by
    rwa [Ne, MonomialOrder.leadingTerm_eq_zero_iff]
  obtain ⟨a1, a2, a3⟩ := hTg hTne
  obtain ⟨b1, b2, b3⟩ := hg h1
  have hlt' : (lx n).degree (sigmaZ n (P - (lx n).leadingTerm P)) ≺[lx n]
      (lx n).degree (sigmaZ n ((lx n).leadingTerm P)) := by
    rw [a2, b2, MonomialOrder.degree_leadingTerm]; exact hlt
  intro _
  have hσP : sigmaZ n P = sigmaZ n ((lx n).leadingTerm P) +
      sigmaZ n (P - (lx n).leadingTerm P) := by rw [← map_add, ← hT]
  rw [hσP]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : sigmaZ n (P - (lx n).leadingTerm P) = - sigmaZ n ((lx n).leadingTerm P) :=
      eq_neg_of_add_eq_zero_right h
    rw [this, MonomialOrder.degree_neg] at hlt'
    exact lt_irrefl _ hlt'
  · rw [MonomialOrder.degree_add_of_lt hlt', a2, MonomialOrder.degree_leadingTerm]
  · rw [MonomialOrder.leadingCoeff_add_of_lt hlt', a3, MonomialOrder.degree_leadingTerm,
      MonomialOrder.leadingCoeff_leadingTerm]

/-- Descent: a nonzero element of lex-minimal leading monomial in a `σ`-stable "relation module" is an
eigenvector of `σ` up to a polynomial factor `c`. -/
theorem S1 (n : ℕ) (R : DRing n → Prop)
    (hsub : ∀ P Q, R P → R Q → R (P - Q))
    (hmul : ∀ (f : Pol) P, R P → R (MvPolynomial.C f * P))
    (hσ : ∀ P, R P → R (sigmaZ n P)) (hne : ∃ P, P ≠ 0 ∧ R P) :
    ∃ P, P ≠ 0 ∧ R P ∧ ∃ c : Pol, c ≠ 0 ∧ ∃ d : ℕ,
      MvPolynomial.C c * sigmaZ n P =
        MvPolynomial.C (Polynomial.X ^ d * c.comp (Polynomial.X + 1)) * P := by
  obtain ⟨P0, hP0, hRP0⟩ := hne
  obtain ⟨_, ⟨P, hP, hRP, rfl⟩, hmin⟩ := WellFounded.has_min
    (wellFounded_lt (α := (lx n).syn))
    {x | ∃ P : DRing n, P ≠ 0 ∧ R P ∧ (lx n).toSyn ((lx n).degree P) = x}
    ⟨_, P0, hP0, hRP0, rfl⟩
  set c := (lx n).leadingCoeff P with hc
  have hc0 : c ≠ 0 := by rwa [hc, Ne, MonomialOrder.leadingCoeff_eq_zero_iff]
  set d := ((lx n).degree P).degree with hd
  obtain ⟨g1, g2, g3⟩ := Good_all n P hP
  have hcomp : c.comp (Polynomial.X + 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at g3
    exact (MonomialOrder.leadingCoeff_ne_zero_iff.2 g1) g3
  have hCc : (MvPolynomial.C c : DRing n) ≠ 0 := by simpa using hc0
  have hk : Polynomial.X ^ d * c.comp (Polynomial.X + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hcomp
  have hCk : (MvPolynomial.C (Polynomial.X ^ d * c.comp (Polynomial.X + 1)) : DRing n) ≠ 0 := by
    simpa using hk
  set A : DRing n := MvPolynomial.C c * sigmaZ n P with hA
  set B : DRing n := MvPolynomial.C (Polynomial.X ^ d * c.comp (Polynomial.X + 1)) * P with hB
  have hA0 : A ≠ 0 := mul_ne_zero hCc g1
  have hB0 : B ≠ 0 := mul_ne_zero hCk hP
  have hAd : (lx n).degree A = (lx n).degree P := by
    rw [hA, MonomialOrder.degree_mul hCc g1, g2, MonomialOrder.degree_C, zero_add]
  have hBd : (lx n).degree B = (lx n).degree P := by
    rw [hB, MonomialOrder.degree_mul hCk hP, MonomialOrder.degree_C, zero_add]
  have hAc : (lx n).leadingCoeff A = c * (c.comp (Polynomial.X + 1) * Polynomial.X ^ d) := by
    rw [hA, MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_C, g3]
  have hBc : (lx n).leadingCoeff B = (Polynomial.X ^ d * c.comp (Polynomial.X + 1)) * c := by
    rw [hB, MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_C]
  have hRm : R (A - B) := hsub _ _ (hmul c _ (hσ _ hRP)) (hmul _ _ hRP)
  by_cases hz : A - B = 0
  · refine ⟨P, hP, hRP, c, hc0, d, ?_⟩
    exact sub_eq_zero.1 hz
  · exfalso
    have hle : (lx n).toSyn ((lx n).degree (A - B)) ≤ (lx n).toSyn ((lx n).degree P) := by
      refine le_trans MonomialOrder.degree_sub_le ?_
      rw [hAd, hBd]; simp
    rcases hle.lt_or_eq with hlt | heq
    · exact hmin _ ⟨_, hz, hRm, rfl⟩ hlt
    · have heq' := (lx n).toSyn.injective heq
      have hl : (lx n).leadingCoeff (A - B) = 0 := by
        rw [MonomialOrder.leadingCoeff, heq', MvPolynomial.coeff_sub]
        have h1 : A.coeff ((lx n).degree P) = (lx n).leadingCoeff A := by
          rw [MonomialOrder.leadingCoeff, hAd]
        have h2 : B.coeff ((lx n).degree P) = (lx n).leadingCoeff B := by
          rw [MonomialOrder.leadingCoeff, hBd]
        rw [h1, h2, hAc, hBc]; ring
      exact (MonomialOrder.leadingCoeff_ne_zero_iff.2 hz) hl

end TuriMath.HolderTheorem
