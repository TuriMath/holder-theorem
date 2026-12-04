import Theorems.HolderTheorem.Defs

namespace TuriMath.HolderTheorem

open MvPolynomial

lemma tauA_X_mul (a : ℕ → ℂ) (j : ℕ) (p : MvPolynomial ℕ ℂ) :
    tauA a (X j * p) = (X j + C (a j)) * tauA a p := by
  simp [tauA]

lemma coeff_step (c : ℂ) (j : ℕ) (p : MvPolynomial ℕ ℂ) (γ : ℕ →₀ ℕ) :
    ((X j + C c) * p).coeff (γ + Finsupp.single j 1) =
      p.coeff γ + c * p.coeff (γ + Finsupp.single j 1) := by
  rw [add_mul, MvPolynomial.coeff_add, add_comm γ, coeff_X_mul, coeff_C_mul, add_comm]

lemma coeff_step0 (c : ℂ) (j : ℕ) (p : MvPolynomial ℕ ℂ) (γ : ℕ →₀ ℕ) (h : γ j = 0) :
    ((X j + C c) * p).coeff γ = c * p.coeff γ := by
  classical
  rw [add_mul, MvPolynomial.coeff_add, coeff_X_mul', coeff_C_mul]
  simp [Finsupp.mem_support_iff, h]

lemma decomp_single (γ : ℕ →₀ ℕ) (j : ℕ) (h : γ j ≠ 0) :
    ∃ γ', γ = γ' + Finsupp.single j 1 := by
  refine ⟨γ - Finsupp.single j 1, ?_⟩
  rw [tsub_add_cancel_of_le]
  rw [Finsupp.single_le_iff]; omega

lemma deg_add_single (γ : ℕ →₀ ℕ) (j : ℕ) :
    (γ + Finsupp.single j 1).degree = γ.degree + 1 := by
  rw [map_add, Finsupp.degree_single]

lemma monomial_step (m' : ℕ →₀ ℕ) (j : ℕ) :
    (monomial (m' + Finsupp.single j 1) (1:ℂ)) = X j * monomial m' 1 := by
  rw [X, monomial_mul_monomial, add_comm]; simp

lemma tauA_monomial (a : ℕ → ℂ) (N : ℕ) : ∀ (n : ℕ) (m : ℕ →₀ ℕ), m.degree = n →
    (∀ i, m i ≠ 0 → i < N) →
    (∀ γ : ℕ →₀ ℕ, n < γ.degree → (tauA a (monomial m 1)).coeff γ = 0) ∧
    (∀ γ : ℕ →₀ ℕ, γ.degree = n →
      (tauA a (monomial m 1)).coeff γ = if γ = m then 1 else 0) ∧
    (∀ γ : ℕ →₀ ℕ, γ.degree + 1 = n → (tauA a (monomial m 1)).coeff γ =
      ∑ i ∈ Finset.range N, ((γ i : ℂ) + 1) * a i *
        (if γ + Finsupp.single i 1 = m then 1 else 0)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro m hm _
    have : m = 0 := (Finsupp.degree_eq_zero_iff m).1 hm
    subst this
    have h1 : tauA a (monomial (0 : ℕ →₀ ℕ) (1:ℂ)) = 1 := by simp
    rw [h1]
    refine ⟨?_, ?_, ?_⟩
    · intro γ hγ
      rw [coeff_one]
      have : γ ≠ 0 := by
        intro h; subst h; simp at hγ
      simp [Ne.symm this]
    · intro γ hγ
      have : γ = 0 := (Finsupp.degree_eq_zero_iff γ).1 hγ
      subst this; simp [coeff_one]
    · intro γ hγ; omega
  | succ n ih =>
    intro m hm hN
    have hne : m ≠ 0 := by
      intro h; subst h; simp at hm
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (Finsupp.ext hc)
    obtain ⟨m', rfl⟩ := decomp_single m j hj
    rw [deg_add_single] at hm
    have hm' : m'.degree = n := by omega
    have hjN : j < N := hN j (by simp)
    have hN' : ∀ i, m' i ≠ 0 → i < N := by
      intro i hi
      apply hN i
      simp only [Finsupp.add_apply]; omega
    obtain ⟨A, B, C'⟩ := ih m' hm' hN'
    rw [monomial_step, tauA_X_mul]
    refine ⟨?_, ?_, ?_⟩
    · intro γ hγ
      by_cases hg : γ j = 0
      · rw [coeff_step0 _ _ _ _ hg]
        rw [A γ (by omega)]; simp
      · obtain ⟨γ', rfl⟩ := decomp_single γ j hg
        rw [deg_add_single] at hγ
        rw [coeff_step, A γ' (by omega), A _ (by rw [deg_add_single]; omega)]; simp
    · intro γ hγ
      by_cases hg : γ j = 0
      · rw [coeff_step0 _ _ _ _ hg]
        rw [A γ (by omega)]
        have : γ ≠ m' + Finsupp.single j 1 := by
          intro h; subst h; simp at hg
        simp [this]
      · obtain ⟨γ', rfl⟩ := decomp_single γ j hg
        rw [deg_add_single] at hγ
        rw [coeff_step, B γ' (by omega), A _ (by rw [deg_add_single]; omega)]
        simp
    · intro γ hγ
      by_cases hg : γ j = 0
      · rw [coeff_step0 _ _ _ _ hg, B γ (by omega)]
        rw [Finset.sum_eq_single j]
        · have : (γ + Finsupp.single j 1 = m' + Finsupp.single j 1) ↔ γ = m' := by simp
          simp [this, hg]
        · intro i _ hij
          have : γ + Finsupp.single i 1 ≠ m' + Finsupp.single j 1 := by
            intro h
            have := congrArg (fun f => f j) h
            simp [Finsupp.single_apply, hg, Ne.symm hij] at this
          simp [this]
        · intro h; exact absurd (Finset.mem_range.2 hjN) h
      · obtain ⟨γ', rfl⟩ := decomp_single γ j hg
        rw [deg_add_single] at hγ
        rw [coeff_step, C' γ' (by omega), B _ (by rw [deg_add_single]; omega)]
        have key : ∀ i, (((γ' + Finsupp.single j 1 : ℕ →₀ ℕ) i : ℂ) + 1) * a i *
            (if γ' + Finsupp.single j 1 + Finsupp.single i 1 = m' + Finsupp.single j 1
              then 1 else 0) =
            ((γ' i : ℂ) + 1) * a i * (if γ' + Finsupp.single i 1 = m' then 1 else 0) +
            (if j = i then a i * (if γ' + Finsupp.single i 1 = m' then 1 else 0) else 0) := by
          intro i
          have e : (γ' + Finsupp.single j 1 + Finsupp.single i 1 = m' + Finsupp.single j 1) ↔
              γ' + Finsupp.single i 1 = m' := by
            rw [add_right_comm]; exact add_left_inj _
          rw [if_congr e rfl rfl]
          by_cases hij : j = i
          · subst hij; simp [Finsupp.single_apply]; split_ifs <;> ring
          · simp [Finsupp.single_apply, hij, Finsupp.add_apply]
        rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib,
          Finset.sum_ite_eq (Finset.range N) j, if_pos (Finset.mem_range.2 hjN)]


lemma coeff_eq_sum_monomial (Q : MvPolynomial ℕ ℂ) (δ : ℕ →₀ ℕ) :
    Q.coeff δ = ∑ m ∈ Q.support, (monomial m (Q.coeff m)).coeff δ := by
  conv_lhs => rw [as_sum Q]
  simp [MvPolynomial.coeff_sum]

lemma tauA_coeff_sum (a : ℕ → ℂ) (Q : MvPolynomial ℕ ℂ) (γ : ℕ →₀ ℕ) :
    (tauA a Q).coeff γ =
      ∑ m ∈ Q.support, Q.coeff m * (tauA a (monomial m 1)).coeff γ := by
  conv_lhs => rw [as_sum Q]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : monomial m (Q.coeff m) = C (Q.coeff m) * monomial m 1 := by
    simp [C_mul_monomial]
  rw [this, map_mul, tauA, MvPolynomial.eval₂Hom_C, ← tauA, coeff_C_mul]

lemma deg_le_of_mem_support (Q : MvPolynomial ℕ ℂ) (e : ℕ) (hQ : Q.totalDegree ≤ e)
    (m : ℕ →₀ ℕ) (hm : m ∈ Q.support) : m.degree ≤ e :=
  le_trans (MvPolynomial.le_totalDegree hm) hQ

lemma exists_bound (m : ℕ →₀ ℕ) : ∃ N, ∀ i, m i ≠ 0 → i < N := by
  refine ⟨m.support.sup id + 1, fun i hi => ?_⟩
  have : i ≤ m.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hi)
  omega

/-- Top-degree coefficients are invariant under translation. -/
theorem coeff_tauA_top (a : ℕ → ℂ) (Q : MvPolynomial ℕ ℂ) (e : ℕ) (hQ : Q.totalDegree ≤ e)
    (γ : ℕ →₀ ℕ) (hγ : γ.degree = e) : (tauA a Q).coeff γ = Q.coeff γ := by
  classical
  rw [tauA_coeff_sum, coeff_eq_sum_monomial Q γ]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := deg_le_of_mem_support Q e hQ m hm
  obtain ⟨N, hN⟩ := exists_bound m
  obtain ⟨A, B, -⟩ := tauA_monomial a N m.degree m rfl hN
  rw [coeff_monomial]
  rcases Nat.lt_or_ge m.degree e with h | h
  · rw [A γ (by omega)]
    have : m ≠ γ := by intro h'; subst h'; omega
    simp [this]
  · rw [B γ (by omega)]
    by_cases h' : m = γ
    · subst h'; simp
    · simp [h', Ne.symm h']

/-- Next-to-top coefficients pick up `∑ (γ'_i+1) a_i coeff(γ'+e_i)`. -/
theorem coeff_tauA_next (a : ℕ → ℂ) (Q : MvPolynomial ℕ ℂ) (e N : ℕ) (hQ : Q.totalDegree ≤ e)
    (hN : ∀ i ∈ Q.vars, i < N) (γ : ℕ →₀ ℕ) (hγ : γ.degree + 1 = e) :
    (tauA a Q).coeff γ = Q.coeff γ +
      ∑ i ∈ Finset.range N, ((γ i : ℂ) + 1) * a i * Q.coeff (γ + Finsupp.single i 1) := by
  classical
  rw [tauA_coeff_sum, coeff_eq_sum_monomial Q γ]
  simp_rw [coeff_eq_sum_monomial Q (γ + Finsupp.single _ 1), Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range N), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := deg_le_of_mem_support Q e hQ m hm
  have hmN : ∀ i, m i ≠ 0 → i < N := fun i hi =>
    hN i ((mem_vars_iff_mem_support i).2 ⟨m, hm, Finsupp.mem_support_iff.2 hi⟩)
  obtain ⟨A, B, C'⟩ := tauA_monomial a N m.degree m rfl hmN
  have hne : ∀ i, m = γ + Finsupp.single i 1 → m.degree = γ.degree + 1 := by
    intro i h; rw [h, deg_add_single]
  simp_rw [coeff_monomial]
  rcases Nat.lt_or_ge m.degree e with h | h
  · rcases Nat.lt_or_ge m.degree γ.degree with h2 | h2
    · rw [A γ h2]
      have : m ≠ γ := by intro h'; subst h'; omega
      simp only [this, ite_false, mul_zero, zero_add]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      have : m ≠ γ + Finsupp.single i 1 := fun h' => by have := hne i h'; omega
      simp [this]
    · have h3 : m.degree = γ.degree := by omega
      rw [B γ h3.symm]
      have : ∀ i, m ≠ γ + Finsupp.single i 1 := fun i h' => by have := hne i h'; omega
      simp only [this, ite_false, mul_zero, Finset.sum_const_zero, add_zero]
      by_cases h' : m = γ
      · subst h'; simp
      · simp [h', Ne.symm h']
  · have h3 : m.degree = γ.degree + 1 := by omega
    have hmg : m ≠ γ := by intro h'; subst h'; omega
    rw [C' γ h3.symm]
    simp only [hmg, ite_false, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h' : γ + Finsupp.single i 1 = m
    · rw [if_pos h'.symm, if_pos h']; ring
    · simp [h', Ne.symm h']

end TuriMath.HolderTheorem
