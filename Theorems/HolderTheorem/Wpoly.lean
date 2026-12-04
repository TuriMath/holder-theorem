import Theorems.HolderTheorem.Defs

namespace TuriMath.HolderTheorem

open MvPolynomial

theorem Wpoly_zero : Wpoly 0 = 1 := by
  rw [Wpoly]

theorem Wpoly_succ (k : ℕ) : Wpoly (k + 1) = ∑ i ∈ Finset.range (k + 1),
    (Nat.choose k i : MvPolynomial ℕ ℂ) * MvPolynomial.X i * Wpoly (k - i) := by
  rw [Wpoly, Finset.sum_range (fun i => (Nat.choose k i : MvPolynomial ℕ ℂ) * MvPolynomial.X i *
    Wpoly (k - i))]

theorem aShift_zero (z : ℂ) : aShift 0 z = 1 / z := by
  simp [aShift]

theorem aShift_succ (z : ℂ) (hz : z ≠ 0) (i : ℕ) :
    aShift (i + 1) z = -((i : ℂ) + 1) * aShift i z / z := by
  unfold aShift
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem tau_X (z : ℂ) (i : ℕ) : tau z (MvPolynomial.X i) = MvPolynomial.X i + C (aShift i z) := by
  simp [tau, tauA]

theorem Wpoly_tau_B (z : ℂ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : MvPolynomial ℕ ℂ) * MvPolynomial.X i *
      (C (((m - i : ℕ) : ℂ) / z) * Wpoly (m - i - 1)) = C ((m : ℂ) / z) * Wpoly m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ, Wpoly_succ, Finset.mul_sum]
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, map_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have h : (n.choose i : ℂ) * ((n : ℂ) + 1) = ((n + 1).choose i : ℂ) * ((n + 1 - i : ℕ) : ℂ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n i
    have e : n + 1 - i - 1 = n - i := by omega
    rw [e]
    have h2 : C (((n + 1 - i : ℕ) : ℂ) / z) * ((Nat.choose (n+1) i : MvPolynomial ℕ ℂ)) =
        C (((n + 1 : ℕ) : ℂ) / z) * (Nat.choose n i : MvPolynomial ℕ ℂ) := by
      have : (C ((((n + 1 - i : ℕ) : ℂ) / z) * ((n + 1).choose i : ℂ)) : MvPolynomial ℕ ℂ) =
          C ((((n + 1 : ℕ) : ℂ) / z) * (n.choose i : ℂ)) := by
        congr 1
        push_cast at h ⊢
        linear_combination (-(1 / z)) * h
      simpa [map_mul] using this
    linear_combination (MvPolynomial.X i * Wpoly (n - i)) * h2

theorem Wpoly_tau_C (z : ℂ) (hz : z ≠ 0) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : MvPolynomial ℕ ℂ) * C (aShift i z) *
      (Wpoly (m - i) + C (((m - i : ℕ) : ℂ) / z) * Wpoly (m - i - 1)) =
      C (1 / z) * Wpoly m := by
  have hsplit : ∀ i ∈ Finset.range (m + 1),
      (Nat.choose m i : MvPolynomial ℕ ℂ) * C (aShift i z) *
        (Wpoly (m - i) + C (((m - i : ℕ) : ℂ) / z) * Wpoly (m - i - 1)) =
      (Nat.choose m i : MvPolynomial ℕ ℂ) * C (aShift i z) * Wpoly (m - i) +
        (Nat.choose m i : MvPolynomial ℕ ℂ) * C (aShift i z) *
          (C (((m - i : ℕ) : ℂ) / z) * Wpoly (m - i - 1)) := fun i _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  set u : ℕ → MvPolynomial ℕ ℂ := fun i =>
    (Nat.choose m i : MvPolynomial ℕ ℂ) * C (aShift i z) * Wpoly (m - i) with hu
  set v : ℕ → MvPolynomial ℕ ℂ := fun i =>
    (Nat.choose m i : MvPolynomial ℕ ℂ) * C (aShift i z) *
          (C (((m - i : ℕ) : ℂ) / z) * Wpoly (m - i - 1)) with hv
  have hv_last : v m = 0 := by simp [hv]
  have hvu : ∀ i ∈ Finset.range m, v i = -u (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h : ((m.choose (i + 1) : ℕ) : ℂ) * ((i : ℂ) + 1) = (m.choose i : ℂ) * ((m - i : ℕ) : ℂ) := by
      exact_mod_cast Nat.choose_succ_right_eq m i
    have e : m - i - 1 = m - (i + 1) := by omega
    have s : (m.choose i : ℂ) * aShift i z * (((m - i : ℕ) : ℂ) / z) =
        -((m.choose (i + 1) : ℂ) * aShift (i + 1) z) := by
      rw [aShift_succ z hz]
      field_simp
      linear_combination (-(aShift i z)) * h
    have s' := congrArg (fun c : ℂ => (C c : MvPolynomial ℕ ℂ)) s
    simp only [map_mul, map_neg, map_natCast] at s'
    simp only [hv, hu, e]
    linear_combination (Wpoly (m - (i + 1))) * s'
  rw [Finset.sum_range_succ v m, hv_last, add_zero, Finset.sum_congr rfl hvu,
    Finset.sum_neg_distrib, Finset.sum_range_succ' u m]
  simp [hu, aShift_zero]

/-- `W_k(V + a(z)) = W_k(V) + (k/z) W_{k-1}(V)`. -/
theorem Wpoly_tau (z : ℂ) (hz : z ≠ 0) (k : ℕ) :
    tau z (Wpoly k) = Wpoly k + MvPolynomial.C ((k : ℂ) / z) * Wpoly (k - 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [Wpoly_zero]
    | succ m =>
      have h1 : tau z (Wpoly (m + 1)) = ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : MvPolynomial ℕ ℂ) * (MvPolynomial.X i + C (aShift i z)) *
            (Wpoly (m - i) + C (((m - i : ℕ) : ℂ) / z) * Wpoly (m - i - 1)) := by
        rw [Wpoly_succ, map_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [map_mul, map_mul, map_natCast, tau_X, ih (m - i) (by omega)]
      have h2 : ∀ i ∈ Finset.range (m + 1),
          (Nat.choose m i : MvPolynomial ℕ ℂ) * (MvPolynomial.X i + C (aShift i z)) *
            (Wpoly (m - i) + C (((m - i : ℕ) : ℂ) / z) * Wpoly (m - i - 1)) =
          (Nat.choose m i : MvPolynomial ℕ ℂ) * MvPolynomial.X i * Wpoly (m - i) +
          (Nat.choose m i : MvPolynomial ℕ ℂ) * MvPolynomial.X i *
            (C (((m - i : ℕ) : ℂ) / z) * Wpoly (m - i - 1)) +
          (Nat.choose m i : MvPolynomial ℕ ℂ) * C (aShift i z) *
            (Wpoly (m - i) + C (((m - i : ℕ) : ℂ) / z) * Wpoly (m - i - 1)) :=
        fun i _ => by ring
      rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Wpoly_succ, Wpoly_tau_B, Wpoly_tau_C z hz]
      have : (C (((m + 1 : ℕ) : ℂ) / z) : MvPolynomial ℕ ℂ) = C ((m : ℂ) / z) + C (1 / z) := by
        rw [← map_add]; congr 1; push_cast; ring
      rw [this]
      simp only [Nat.add_sub_cancel]
      ring

theorem Wpoly_split (N : ℕ) (ih : ∀ j ≤ N, (Wpoly j).vars ⊆ Finset.range j) :
    ∃ R : MvPolynomial ℕ ℂ, R.vars ⊆ Finset.range N ∧ Wpoly (N + 1) = MvPolynomial.X N + R := by
  classical
  refine ⟨∑ i ∈ Finset.range N, (Nat.choose N i : MvPolynomial ℕ ℂ) * MvPolynomial.X i *
    Wpoly (N - i), ?_, ?_⟩
  · refine (MvPolynomial.vars_sum_subset _ _).trans ?_
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    rw [Finset.mem_range] at hi ⊢
    have h1 := MvPolynomial.vars_mul ((Nat.choose N i : MvPolynomial ℕ ℂ) * MvPolynomial.X i)
      (Wpoly (N - i)) hx
    rw [Finset.mem_union] at h1
    rcases h1 with h1 | h1
    · have h3 := MvPolynomial.vars_mul (Nat.choose N i : MvPolynomial ℕ ℂ) (MvPolynomial.X i) h1
      rw [Finset.mem_union] at h3
      rcases h3 with h3 | h3
      · rw [← map_natCast (C : ℂ →+* MvPolynomial ℕ ℂ), MvPolynomial.vars_C] at h3
        simp at h3
      · rw [MvPolynomial.vars_X] at h3
        simp at h3; omega
    · have := ih (N - i) (by omega) h1
      rw [Finset.mem_range] at this
      omega
  · rw [Wpoly_succ, Finset.sum_range_succ]
    simp [Wpoly_zero, add_comm]

/-- `W` is triangular: `W_k` only involves `V_0,…,V_{k-1}`. -/
theorem Wpoly_vars (k : ℕ) : (Wpoly k).vars ⊆ Finset.range k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [Wpoly_zero]
    | succ N =>
      obtain ⟨R, hR, h⟩ := Wpoly_split N (fun j hj => ih j (by omega))
      rw [h]
      intro x hx
      have := MvPolynomial.vars_add_subset _ _ hx
      rw [Finset.mem_union] at this
      rw [Finset.mem_range]
      rcases this with h1 | h1
      · rw [MvPolynomial.vars_X] at h1
        simp at h1; omega
      · have := hR h1
        rw [Finset.mem_range] at this
        omega

/-- The map `V ↦ (W_1(V),…,W_N(V))` is onto. -/
theorem Wpoly_surj (N : ℕ) (w : ℕ → ℂ) :
    ∃ v : ℕ → ℂ, ∀ k, 1 ≤ k → k ≤ N → MvPolynomial.eval v (Wpoly k) = w k := by
  induction N with
  | zero => exact ⟨fun _ => 0, fun k h1 h2 => by omega⟩
  | succ N ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨R, hR, h⟩ := Wpoly_split N (fun j _ => Wpoly_vars j)
    have cong : ∀ (p : MvPolynomial ℕ ℂ) (t : ℂ), p.vars ⊆ Finset.range N →
        MvPolynomial.eval (Function.update v N t) p = MvPolynomial.eval v p := by
      intro p t hp
      exact MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => by
        have := Finset.mem_range.1 (hp hi)
        exact Function.update_of_ne (by omega) _ _) rfl
    refine ⟨Function.update v N (w (N + 1) - MvPolynomial.eval v R), fun k hk1 hk2 => ?_⟩
    rcases Nat.lt_or_ge k (N + 1) with hlt | hge
    · rw [cong _ _ ((Wpoly_vars k).trans (Finset.range_subset_range.2 (by omega)))]
      exact hv k hk1 (by omega)
    · have : k = N + 1 := by omega
      subst this
      rw [h, map_add, cong R _ hR, MvPolynomial.eval_X, Function.update_self]
      ring

end TuriMath.HolderTheorem
