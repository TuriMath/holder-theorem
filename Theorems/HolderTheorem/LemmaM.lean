import Theorems.HolderTheorem.PolyDiff
import Theorems.HolderTheorem.Transl

namespace TuriMath.HolderTheorem

open Polynomial

theorem totalDegree_map_evalRingHom_le (w : ℂ) (Φ : MvPolynomial ℕ Pol) :
    (MvPolynomial.map (Polynomial.evalRingHom w) Φ).totalDegree ≤ Φ.totalDegree := by
  apply Finset.sup_le
  intro s hs
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset _ _ hs)

theorem exists_top_coeff (Φ : MvPolynomial ℕ Pol) (hΦ : Φ ≠ 0) :
    ∃ γ : ℕ →₀ ℕ, γ.degree = Φ.totalDegree ∧ Φ.coeff γ ≠ 0 := by
  have hne : Φ.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hΦ (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨γ, hγ, heq⟩ := Finset.exists_mem_eq_sup Φ.support hne (fun s => s.sum fun _ e => e)
  refine ⟨γ, ?_, MvPolynomial.mem_support_iff.mp hγ⟩
  rw [MvPolynomial.totalDegree, heq]
  rfl

theorem coeff_hyp (c : Pol) (j d : ℕ) (Φ : MvPolynomial ℕ Pol)
    (h : ∀ z : ℂ, z ≠ 0 →
      MvPolynomial.C (c.eval z * z ^ j) *
          tau z (MvPolynomial.map (Polynomial.evalRingHom (z + 1)) Φ) =
        MvPolynomial.C (z ^ d * c.eval (z + 1)) *
          MvPolynomial.map (Polynomial.evalRingHom z) Φ)
    (z : ℂ) (hz : z ≠ 0) (γ : ℕ →₀ ℕ) :
    c.eval z * z ^ j *
        (tau z (MvPolynomial.map (Polynomial.evalRingHom (z + 1)) Φ)).coeff γ =
      z ^ d * c.eval (z + 1) * (Φ.coeff γ).eval z := by
  have := congrArg (fun p => p.coeff γ) (h z hz)
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
  exact this

theorem top_poly (c : Pol) (j d : ℕ) (Φ : MvPolynomial ℕ Pol)
    (h : ∀ z : ℂ, z ≠ 0 →
      MvPolynomial.C (c.eval z * z ^ j) *
          tau z (MvPolynomial.map (Polynomial.evalRingHom (z + 1)) Φ) =
        MvPolynomial.C (z ^ d * c.eval (z + 1)) *
          MvPolynomial.map (Polynomial.evalRingHom z) Φ)
    (γ : ℕ →₀ ℕ) (hγ : γ.degree = Φ.totalDegree) :
    c * X ^ j * (Φ.coeff γ).comp (X + 1) = X ^ d * c.comp (X + 1) * Φ.coeff γ := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := ({0} : Set ℂ)ᶜ)
  · intro z hz
    have hz' : z ≠ 0 := hz
    have h1 := coeff_hyp c j d Φ h z hz' γ
    have h2 : (tau z (MvPolynomial.map (Polynomial.evalRingHom (z + 1)) Φ)).coeff γ =
        (Φ.coeff γ).eval (z + 1) := by
      unfold tau
      rw [coeff_tauA_top _ _ Φ.totalDegree
        ((totalDegree_map_evalRingHom_le _ Φ)) γ hγ, MvPolynomial.coeff_map]
      rfl
    rw [h2] at h1
    simp only [Set.mem_ofPred_eq, eval_mul, eval_pow, eval_X, eval_comp, eval_add, eval_one]
    exact h1
  · exact (Set.finite_singleton (0 : ℂ)).infinite_compl

theorem top_kappa (c : Pol) (hc : c ≠ 0) (d : ℕ) (Φ : MvPolynomial ℕ Pol)
    (h : ∀ z : ℂ, z ≠ 0 →
      MvPolynomial.C (c.eval z * z ^ d) *
          tau z (MvPolynomial.map (Polynomial.evalRingHom (z + 1)) Φ) =
        MvPolynomial.C (z ^ d * c.eval (z + 1)) *
          MvPolynomial.map (Polynomial.evalRingHom z) Φ)
    (γ : ℕ →₀ ℕ) (hγ : γ.degree = Φ.totalDegree) :
    ∃ κ : ℂ, Φ.coeff γ = Polynomial.C κ * c := by
  have htop := top_poly c d d Φ h γ hγ
  have h2 : X ^ d * (c * (Φ.coeff γ).comp (X + 1)) =
      X ^ d * (c.comp (X + 1) * Φ.coeff γ) := by linear_combination htop
  have h3 := mul_left_cancel₀ (pow_ne_zero d (X_ne_zero (R := ℂ))) h2
  exact periodic_poly c _ hc h3

theorem lemmaM (c : Pol) (hc : c ≠ 0) (j d : ℕ) (Φ : MvPolynomial ℕ Pol) (hΦ : Φ ≠ 0)
    (h : ∀ z : ℂ, z ≠ 0 →
      MvPolynomial.C (c.eval z * z ^ j) *
          tau z (MvPolynomial.map (Polynomial.evalRingHom (z + 1)) Φ) =
        MvPolynomial.C (z ^ d * c.eval (z + 1)) *
          MvPolynomial.map (Polynomial.evalRingHom z) Φ) :
    j = d ∧ ∃ κ : ℂ, Φ = MvPolynomial.C (Polynomial.C κ * c) := by
  classical
  obtain ⟨γ₀, hγ₀, hg₀⟩ := exists_top_coeff Φ hΦ
  have hj : j = d := by
    have htop := top_poly c j d Φ h γ₀ hγ₀
    exact shift_degree_eq c _ hc hg₀ j d htop
  subst hj
  have hκall := top_kappa c hc j Φ h
  set e := Φ.totalDegree with he
  have he0 : e = 0 := by
    by_contra hne
    obtain ⟨γ, hγ, hg⟩ := exists_top_coeff Φ hΦ
    have hγpos : γ.degree ≠ 0 := by rw [hγ]; exact hne
    have hsupp : γ.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hγpos
      rw [Finsupp.support_eq_empty.mp h0]; simp
    obtain ⟨i, hi⟩ := hsupp
    have hle : Finsupp.single i 1 ≤ γ := by
      rw [Finsupp.single_le_iff]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    set γ' := γ - Finsupp.single i 1 with hγ'
    have hadd : γ' + Finsupp.single i 1 = γ := tsub_add_cancel_of_le hle
    have hdeg' : γ'.degree + 1 = e := by
      have : (γ' + Finsupp.single i 1).degree = γ'.degree + 1 := by
        rw [map_add]; simp
      rw [← this, hadd, hγ]
    have hdeg_l : ∀ l, (γ' + Finsupp.single l 1).degree = e := by
      intro l
      rw [map_add]; simp [← hdeg']
    choose κ hκ using fun l => hκall (γ' + Finsupp.single l 1) (hdeg_l l)
    obtain ⟨N, hN⟩ : ∃ N, ∀ k ∈ Φ.vars, k < N :=
      ⟨Φ.vars.sup id + 1, fun k hk => Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
    have key : ∀ i' < N, ((γ' i' : ℂ) + 1) * κ i' = 0 := by
      apply no_rational_telescope N (fun l => ((γ' l : ℂ) + 1) * κ l) c (Φ.coeff γ') hc
      intro z hz
      have h1 := coeff_hyp c j j Φ h z hz γ'
      have hQ := totalDegree_map_evalRingHom_le (z + 1) Φ
      have hV : ∀ k ∈ (MvPolynomial.map (Polynomial.evalRingHom (z + 1)) Φ).vars, k < N :=
        fun k hk => hN k ((MvPolynomial.vars_map Φ _) hk)
      have h2 := coeff_tauA_next (fun l => aShift l z)
        (MvPolynomial.map (Polynomial.evalRingHom (z + 1)) Φ) e N hQ hV γ' hdeg'
      have h1' : (tau z (MvPolynomial.map (Polynomial.evalRingHom (z + 1)) Φ)).coeff γ' = _ :=
        h2
      rw [h1'] at h1
      simp only [MvPolynomial.coeff_map] at h1
      have hs : ∑ l ∈ Finset.range N, ((γ' l : ℂ) + 1) * aShift l z *
            (Polynomial.evalRingHom (z + 1) (Φ.coeff (γ' + Finsupp.single l 1))) =
          c.eval (z + 1) * ∑ l ∈ Finset.range N, ((γ' l : ℂ) + 1) * κ l * aShift l z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [hκ l]
        simp
        ring
      have h3 : z ^ j * (c.eval z * (Φ.coeff γ').eval (z + 1) +
          c.eval z * c.eval (z + 1) * ∑ l ∈ Finset.range N,
            ((γ' l : ℂ) + 1) * κ l * aShift l z) =
          z ^ j * (c.eval (z + 1) * (Φ.coeff γ').eval z) := by
        simp only [Polynomial.coe_evalRingHom] at hs h1
        linear_combination h1 - (c.eval z * z ^ j) * hs
      exact mul_left_cancel₀ (pow_ne_zero j hz) h3
    have hiV : i ∈ Φ.vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨γ, MvPolynomial.mem_support_iff.mpr hg, hi⟩
    have hk := key i (hN i hiV)
    have hκi : κ i = 0 := by
      rcases mul_eq_zero.mp hk with h0 | h0
      · exact absurd h0 (Nat.cast_add_one_ne_zero _)
      · exact h0
    apply hg
    have := hκ i
    rw [hadd, hκi] at this
    simpa using this
  refine ⟨rfl, ?_⟩
  have hC : Φ = MvPolynomial.C (Φ.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp he0
  obtain ⟨κ, hκ⟩ := hκall 0 (by rw [map_zero]; exact he0.symm)
  exact ⟨κ, by rw [← hκ]; exact hC⟩

end TuriMath.HolderTheorem
