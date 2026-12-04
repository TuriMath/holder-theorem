import Theorems.HolderTheorem.Defs

namespace TuriMath.HolderTheorem

theorem isOpen_U : IsOpen U := by
  have h : IsClosed (Set.range (fun m : ℕ => -(m : ℂ))) := by
    have := Metric.isClosedEmbedding_of_pairwise_le_dist (f := fun m : ℕ => -(m : ℂ)) one_pos (by
        intro a b hab
        rw [Complex.dist_eq]
        have : -(a : ℂ) - -(b : ℂ) = ((b : ℤ) - (a : ℤ) : ℤ) := by push_cast; ring
        rw [this]
        have h1 : ((b : ℤ) - (a : ℤ)) ≠ 0 := by omega
        have h2 : (1 : ℝ) ≤ |(((b : ℤ) - (a : ℤ) : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h1
        calc (1 : ℝ) ≤ _ := h2
          _ = _ := by
            rw [show ((((b : ℤ) - (a : ℤ) : ℤ) : ℂ)) = (((((b : ℤ) - (a : ℤ) : ℤ) : ℝ)) : ℂ) by simp,
              Complex.norm_real, Real.norm_eq_abs])
    exact this.isClosed_range
  have : U = (Set.range (fun m : ℕ => -(m : ℂ)))ᶜ := by
    ext z; simp [U, eq_comm]
  rw [this]; exact h.isOpen_compl

theorem U_add_one (z : ℂ) (hz : z ∈ U) : z + 1 ∈ U := by
  intro m h
  have := hz (m + 1)
  apply this
  push_cast
  linear_combination h

theorem U_ne_zero (z : ℂ) (hz : z ∈ U) : z ≠ 0 := by
  simpa using hz 0

theorem Gamma_diffOn : DifferentiableOn ℂ Complex.Gamma U := fun z hz =>
  (Complex.differentiableAt_Gamma z hz).differentiableWithinAt

theorem iteratedDeriv_diffOn (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k Complex.Gamma) U := by
  induction k with
  | zero => simpa using Gamma_diffOn
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv isOpen_U

theorem iteratedDeriv_diffAt (k : ℕ) (z : ℂ) (hz : z ∈ U) :
    DifferentiableAt ℂ (iteratedDeriv k Complex.Gamma) z :=
  (iteratedDeriv_diffOn k).differentiableAt (isOpen_U.mem_nhds hz)

/-- `Γ^(k)(z+1) = z Γ^(k)(z) + k Γ^(k-1)(z)` for `z ∈ ℂ ∖ ℤ_{≤0}`. -/
theorem Gamma_deriv_shift (k : ℕ) (z : ℂ) (hz : z ∈ U) :
    iteratedDeriv k Complex.Gamma (z + 1) =
      z * iteratedDeriv k Complex.Gamma z + k * iteratedDeriv (k - 1) Complex.Gamma z := by
  induction k generalizing z with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul, add_zero]
    exact Complex.Gamma_add_one z (U_ne_zero z hz)
  | succ k ih =>
    have hev : (fun u => iteratedDeriv k Complex.Gamma (u + 1)) =ᶠ[nhds z]
        (fun u => u * iteratedDeriv k Complex.Gamma u + k * iteratedDeriv (k - 1) Complex.Gamma u) :=
      Filter.eventuallyEq_of_mem (isOpen_U.mem_nhds hz) (fun u hu => ih u hu)
    have h1 := hev.deriv_eq
    rw [deriv_comp_add_const] at h1
    have hk := iteratedDeriv_diffAt k z hz
    have hd : deriv (fun u => u * iteratedDeriv k Complex.Gamma u +
        k * iteratedDeriv (k - 1) Complex.Gamma u) z =
        iteratedDeriv k Complex.Gamma z + z * iteratedDeriv (k + 1) Complex.Gamma z +
          k * iteratedDeriv k Complex.Gamma z := by
      have hk1 : k * deriv (iteratedDeriv (k - 1) Complex.Gamma) z =
          k * iteratedDeriv k Complex.Gamma z := by
        cases k with
        | zero => simp
        | succ m => simp [iteratedDeriv_succ]
      have hk2 := iteratedDeriv_diffAt (k - 1) z hz
      have hh := ((hasDerivAt_id z).mul hk.hasDerivAt).add (hk2.hasDerivAt.const_mul (k : ℂ))
      refine hh.deriv.trans ?_
      simp only [id, one_mul]
      rw [iteratedDeriv_succ]
      linear_combination hk1
    rw [hd] at h1
    rw [← iteratedDeriv_succ] at h1
    rw [h1]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

theorem Rel_sub (n : ℕ) (P Q : DRing n) (hP : Rel n P) (hQ : Rel n Q) : Rel n (P - Q) := by
  intro z hz
  rw [map_sub, map_sub, hP z hz, hQ z hz, sub_zero]

theorem Rel_mul (n : ℕ) (f : Pol) (P : DRing n) (hP : Rel n P) : Rel n (MvPolynomial.C f * P) := by
  intro z hz
  rw [map_mul, map_mul, hP z hz, mul_zero]

/-- evaluation ring hom at `z`. -/
noncomputable def evZ (n : ℕ) (z : ℂ) : DRing n →+* ℂ :=
  (MvPolynomial.eval (fun i : Fin (n + 1) => iteratedDeriv (n - i.val) Complex.Gamma z)).comp
    (MvPolynomial.map (Polynomial.evalRingHom z))

theorem evZ_sigma (n : ℕ) (z : ℂ) (hz : z ∈ U) :
    (evZ n z).comp (sigmaZ n) = evZ n (z + 1) := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp [evZ, sigmaZ, Polynomial.eval_comp]
  · intro i
    simp only [evZ, sigmaZ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
      MvPolynomial.eval_X]
    have := Gamma_deriv_shift (n - i.val) z hz
    rw [this]
    split_ifs with h
    · simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.map_X,
        MvPolynomial.eval_X, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_natCast]
      congr 3
    · have : n - i.val = 0 := by omega
      simp [this]

theorem Rel_sigma (n : ℕ) (P : DRing n) (hP : Rel n P) : Rel n (sigmaZ n P) := by
  intro z hz
  have h := evZ_sigma n z hz
  have h2 := hP (z + 1) (U_add_one z hz)
  have : evZ n z (sigmaZ n P) = evZ n (z + 1) P := by
    rw [← h]; rfl
  exact this.trans h2

theorem glue_eval (n : ℕ) (x : ℂ) (g : Fin (n + 1) → ℂ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ) :
    MvPolynomial.eval g (MvPolynomial.map (Polynomial.evalRingHom x) (glue n P)) =
      MvPolynomial.eval (fun o => o.elim x (fun k => g (Fin.rev k))) P := by
  have : (MvPolynomial.eval g).comp ((MvPolynomial.map (Polynomial.evalRingHom x)).comp
      (glue n : MvPolynomial (Option (Fin (n + 1))) ℂ →+* DRing n)) =
      MvPolynomial.eval (fun o => o.elim x (fun k => g (Fin.rev k))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [glue]
    · intro o
      cases o <;> simp [glue]
  exact congrArg (fun F => F P) this

theorem glue_ne_zero (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ) (hP : P ≠ 0) :
    glue n P ≠ 0 := by
  intro h
  apply hP
  apply MvPolynomial.funext
  intro v
  have := glue_eval n (v none) (fun i => v (some (Fin.rev i))) P
  rw [h] at this
  simp only [map_zero] at this
  rw [map_zero, this]
  have e : v = (fun o : Option (Fin (n + 1)) => o.elim (v none) (fun k => v (some k.rev.rev))) := by
    funext o; cases o <;> simp
  rw [← e]

theorem glue_Rel (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (hv : ∀ z : ℂ, (∀ m : ℕ, z ≠ -(m : ℂ)) →
      MvPolynomial.eval (fun i : Option (Fin (n + 1)) =>
        i.elim z (fun k => iteratedDeriv (k : ℕ) Complex.Gamma z)) P = 0) :
    Rel n (glue n P) := by
  intro z hz
  rw [glue_eval]
  have e : (fun o : Option (Fin (n + 1)) =>
      o.elim z (fun k => iteratedDeriv (n - k.rev.val) Complex.Gamma z)) =
      (fun i : Option (Fin (n + 1)) => i.elim z (fun k => iteratedDeriv (k : ℕ) Complex.Gamma z)) := by
    funext o
    cases o with
    | none => rfl
    | some k =>
      simp only [Option.elim_some, Fin.val_rev]
      congr 1
      omega
  simp only [e]
  exact hv z hz

/-- Final contradiction: no nonzero `κ c Z_n^d` is a relation. -/
theorem not_Rel_monomial (n : ℕ) (c : Pol) (hc : c ≠ 0) (d : ℕ) (κ : ℂ) (hκ : κ ≠ 0) :
    ¬ Rel n (MvPolynomial.C (Polynomial.C κ * c) * MvPolynomial.X (Fin.last n) ^ d) := by
  intro hR
  have hex : ∃ m : ℕ, c.eval ((m : ℂ) + 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hc
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ) + 1)
    · intro a b hab; simpa using hab
    · intro m; exact hcon m
  obtain ⟨m, hm⟩ := hex
  have hzU : ((m : ℂ) + 1) ∈ U := by
    intro j h
    have : ((m + 1 + j : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
    have := Nat.cast_eq_zero.mp this
    omega
  have h := hR _ hzU
  simp only [map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Fin.val_last, Nat.sub_self, iteratedDeriv_zero, Polynomial.coe_evalRingHom,
    Polynomial.eval_C] at h
  have hg : Complex.Gamma ((m : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero hzU
  exact mul_ne_zero (mul_ne_zero hκ hm) (pow_ne_zero _ hg) h

end TuriMath.HolderTheorem
