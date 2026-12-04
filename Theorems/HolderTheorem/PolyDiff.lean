import Theorems.HolderTheorem.Defs

namespace TuriMath.HolderTheorem

open Polynomial

/-- (a') A rational function `g/c` with `(g/c)(X+1) = (g/c)(X)` is constant. -/
theorem periodic_poly (c g : Pol) (hc : c ≠ 0)
    (h : c * g.comp (X + 1) = c.comp (X + 1) * g) : ∃ κ : ℂ, g = Polynomial.C κ * c := by
  classical
  have hfin : (c.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  obtain ⟨B, hB⟩ := (hfin.image Complex.re).bddAbove
  set z0 : ℂ := ((B + 1 : ℝ) : ℂ) with hz0
  have hne : ∀ k : ℕ, c.eval (z0 + k) ≠ 0 := by
    intro k hk
    have hmem : z0 + k ∈ (c.roots.toFinset : Set ℂ) := by
      simp [Polynomial.mem_roots hc, hk]
    have := hB (Set.mem_image_of_mem Complex.re hmem)
    simp [hz0] at this
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  set κ : ℂ := g.eval z0 / c.eval z0 with hκ
  have hk : ∀ k : ℕ, g.eval (z0 + k) = κ * c.eval (z0 + k) := by
    intro k
    induction k with
    | zero =>
      have := hne 0
      simp only [Nat.cast_zero, add_zero] at this ⊢
      rw [hκ]; field_simp
    | succ k ih =>
      have h1 := congrArg (Polynomial.eval (z0 + k)) h
      simp only [eval_mul, eval_comp, eval_add, eval_X, eval_one] at h1
      have h2 := hne k
      push_cast
      rw [← add_assoc]
      rw [ih] at h1
      apply mul_left_cancel₀ h2
      linear_combination h1
  refine ⟨κ, ?_⟩
  rw [← sub_eq_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => z0 + k)
  · intro a b hab
    simpa using hab
  · intro k
    simp [IsRoot, hk k]

/-- (c') degree comparison. -/
theorem shift_degree_eq (c g : Pol) (hc : c ≠ 0) (hg : g ≠ 0) (j d : ℕ)
    (h : c * X ^ j * g.comp (X + 1) = X ^ d * c.comp (X + 1) * g) : j = d := by
  have hcne : c.natDegree + 0 = c.natDegree := rfl
  have hcomp : ∀ p : Pol, (p.comp (X + 1)).natDegree = p.natDegree := by
    intro p
    rw [Polynomial.natDegree_comp]
    simp
  have hc1 : c.comp (X + 1) ≠ 0 := by
    intro h0
    have := hcomp c
    rw [h0] at this
    have h2 : c.natDegree = 0 := by simpa using this.symm
    rw [Polynomial.natDegree_eq_zero] at h2
    obtain ⟨x, hx⟩ := h2
    rw [← hx] at h0
    simp at h0
    apply hc; rw [← hx]; simp [h0]
  have hg1 : g.comp (X + 1) ≠ 0 := by
    intro h0
    have := hcomp g
    rw [h0] at this
    have h2 : g.natDegree = 0 := by simpa using this.symm
    rw [Polynomial.natDegree_eq_zero] at h2
    obtain ⟨x, hx⟩ := h2
    rw [← hx] at h0
    simp at h0
    apply hg; rw [← hx]; simp [h0]
  have := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_mul (mul_ne_zero hc (pow_ne_zero _ X_ne_zero)) hg1,
    Polynomial.natDegree_mul hc (pow_ne_zero _ X_ne_zero),
    Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hc1) hg,
    Polynomial.natDegree_mul (pow_ne_zero _ X_ne_zero) hc1] at this
  simp only [natDegree_pow, natDegree_X, hcomp] at this
  omega

/-- (b') No rational function `g/c` has `(g/c)(z+1) - (g/c)(z) = -∑ κ_i a_i(z)` unless all `κ_i = 0`. -/
theorem no_rational_telescope (N : ℕ) (κ : ℕ → ℂ) (c g : Pol) (hc : c ≠ 0)
    (h : ∀ z : ℂ, z ≠ 0 → c.eval z * g.eval (z + 1) +
        c.eval z * c.eval (z + 1) * ∑ i ∈ Finset.range N, κ i * aShift i z =
        c.eval (z + 1) * g.eval z) :
    ∀ i < N, κ i = 0 := by
  classical
  intro i0 hi0
  by_contra hne
  obtain ⟨hh, hhdef⟩ : ∃ hh : ℂ → ℂ, hh = fun z => ∑ i ∈ Finset.range N, κ i * aShift i z :=
    ⟨_, rfl⟩
  have hS : ((Finset.range N).filter (fun i => κ i ≠ 0)).Nonempty :=
    ⟨i0, by simp [hi0, hne]⟩
  set J := ((Finset.range N).filter (fun i => κ i ≠ 0)).max' hS with hJdef
  have hJmem : J ∈ (Finset.range N).filter (fun i => κ i ≠ 0) := Finset.max'_mem _ _
  have hJle : ∀ i ∈ (Finset.range N).filter (fun i => κ i ≠ 0), i ≤ J :=
    fun i hi => Finset.le_max' _ _ hi
  simp only [Finset.mem_filter, Finset.mem_range] at hJmem hJle
  have hJN : J < N := hJmem.1
  have hκJ : κ J ≠ 0 := hJmem.2
  have hzero : ∀ i < N, J < i → κ i = 0 := by
    intro i hi hJi
    by_contra hk
    have := hJle i ⟨hi, hk⟩
    omega
  set q : ℂ → ℂ := fun z => ∑ i ∈ Finset.range (J + 1),
    κ i * ((-1) ^ i * (i.factorial : ℂ) * z ^ (J - i)) with hqdef
  have hq : ∀ z : ℂ, z ≠ 0 → z ^ (J + 1) * hh z = q z := by
    intro z hz
    simp only [hhdef, hqdef]
    rw [← Finset.sum_subset (s₁ := Finset.range (J + 1)) (s₂ := Finset.range N)
      (by intro i hi; simp at hi ⊢; omega)]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ J := by simp at hi; omega
      have : z ^ (J + 1) = z ^ (i + 1) * z ^ (J - i) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      unfold aShift
      field_simp
    · intro i hi hi2
      simp at hi hi2
      rw [hzero i hi (by omega)]; simp
  have hqlim : Filter.Tendsto q (nhdsWithin 0 {0}ᶜ) (nhds (q 0)) :=
    ((by fun_prop : Continuous q).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hq0 : q 0 ≠ 0 := by
    simp only [hqdef]
    rw [Finset.sum_eq_single J]
    · simp [hκJ, Nat.factorial_ne_zero]
    · intro i hi hiJ
      have : 0 < J - i := by simp at hi; omega
      simp [zero_pow this.ne']
    · simp
  -- the step identity
  have hstep : ∀ w : ℂ, w ≠ 0 → c.eval w ≠ 0 → c.eval (w + 1) ≠ 0 →
      g.eval (w + 1) / c.eval (w + 1) - g.eval w / c.eval w = - hh w := by
    intro w hw h1 h2
    have := h w hw
    field_simp
    simp only [hhdef]
    linear_combination this
  have tele : ∀ (z0 : ℂ) (n : ℕ), (∀ s < n, z0 + s ≠ 0 ∧ c.eval (z0 + s) ≠ 0 ∧
      c.eval (z0 + s + 1) ≠ 0) →
      g.eval (z0 + n) / c.eval (z0 + n) - g.eval z0 / c.eval z0
        = - ∑ s ∈ Finset.range n, hh (z0 + s) := by
    intro z0 n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hgood
      have h1 := ih (fun s hs => hgood s (by omega))
      obtain ⟨a1, a2, a3⟩ := hgood n (by omega)
      have h2 := hstep _ a1 a2 a3
      rw [Finset.sum_range_succ]
      push_cast
      rw [← add_assoc]
      linear_combination h1 + h2
  -- choose M
  have hfin : (c.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  obtain ⟨B, hB⟩ := (hfin.image (fun r : ℂ => ‖r‖)).bddAbove
  set M : ℕ := ⌈B⌉₊ + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have hcM : ∀ x : ℂ, ‖x‖ = M → c.eval x ≠ 0 := by
    intro x hx h0
    have hmem : x ∈ (c.roots.toFinset : Set ℂ) := by
      simp [Polynomial.mem_roots hc, h0]
    have := hB (Set.mem_image_of_mem (fun r : ℂ => ‖r‖) hmem)
    simp only [hx] at this
    have h3 := Nat.le_ceil B
    have : (M : ℝ) = ⌈B⌉₊ + 1 := by simp [hM]
    linarith
  have hcM1 : c.eval (M : ℂ) ≠ 0 := hcM _ (by simp)
  have hcM2 : c.eval (-(M : ℂ)) ≠ 0 := hcM _ (by simp)
  -- eventually good
  set F : Finset ℂ := (c.roots.toFinset ×ˢ Finset.range (2 * M + 1)).image
      (fun p => p.1 + M - (p.2 : ℂ)) ∪
      (Finset.range (2 * M + 1)).image (fun s : ℕ => (M : ℂ) - s) with hF
  have hev0 : ∀ᶠ z in nhds (0 : ℂ), z ∉ F.erase 0 := by
    have : IsOpen ((F.erase 0 : Finset ℂ) : Set ℂ)ᶜ :=
      (Finset.finite_toSet _).isClosed.isOpen_compl
    exact this.mem_nhds (by simp)
  have hev : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, ∀ s ∈ Finset.range (2 * M + 1),
      z - (M:ℂ) + (s:ℂ) ≠ 0 ∧ c.eval (z - (M:ℂ) + (s:ℂ)) ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hev0, self_mem_nhdsWithin] with z hz hz0
    have hz0' : z ≠ 0 := hz0
    have hzF : z ∉ F := by
      intro hzF; exact hz (Finset.mem_erase.2 ⟨hz0', hzF⟩)
    intro s hs
    constructor
    · intro h0
      apply hzF
      rw [hF]
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      exact ⟨s, hs, by linear_combination -h0⟩
    · intro h0
      apply hzF
      rw [hF]
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨(z - M + s, s), ?_, by simp <;> ring⟩
      refine Finset.mem_product.2 ⟨?_, hs⟩
      simp [Polynomial.mem_roots hc, h0]
  -- continuity of hh away from 0
  have hcont : ∀ w : ℂ, w ≠ 0 → ContinuousAt hh w := by
    intro w hw
    have hterm : ∀ i : ℕ, ContinuousAt (fun z : ℂ => κ i * aShift i z) w := by
      intro i
      have hp : ContinuousAt (fun z : ℂ => z ^ (i + 1)) w := (continuousAt_id (x := w)).pow _
      have hp0 : w ^ (i + 1) ≠ 0 := pow_ne_zero _ hw
      have hd : ContinuousAt (fun z : ℂ => (-1) ^ i * (i.factorial : ℂ) / z ^ (i + 1)) w :=
        ContinuousAt.div (f := fun _ : ℂ => (-1 : ℂ) ^ i * (i.factorial : ℂ))
          (g := fun z : ℂ => z ^ (i + 1)) continuousAt_const hp hp0
      exact continuousAt_const.mul hd
    rw [hhdef]
    have := tendsto_finsetSum (Finset.range N) (f := fun i z => κ i * aShift i z)
      (x := nhds w) (a := fun i => κ i * aShift i w) (fun i _ => hterm i)
    exact this
  set G : ℂ → ℂ := fun z => -(g.eval (z + M) / c.eval (z + M) - g.eval (z - M) / c.eval (z - M))
      - ∑ s ∈ (Finset.range (2 * M)).erase M, hh (z - M + s) with hG
  have hGc : ContinuousAt G 0 := by
    simp only [hG]
    apply ContinuousAt.sub
    · apply ContinuousAt.neg
      apply ContinuousAt.sub
      · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hcM1)
      · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa [sub_eq_add_neg] using hcM2)
    · refine tendsto_finsetSum _ ?_
      intro s hs
      have hs' := Finset.mem_erase.1 hs
      have hsM : (s : ℂ) ≠ M := by exact_mod_cast hs'.1
      have hne0 : (0 : ℂ) - M + s ≠ 0 := by
        intro h0; apply hsM; linear_combination h0
      exact ContinuousAt.comp_of_eq (hcont _ hne0) (by fun_prop) (by simp)
  have hGeq : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, G z = hh z := by
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hz0
    have hgood : ∀ s < 2 * M, (z - M) + s ≠ 0 ∧ c.eval ((z - M) + s) ≠ 0 ∧
        c.eval ((z - M) + s + 1) ≠ 0 := by
      intro s hs
      refine ⟨(hz s (by simp; omega)).1, (hz s (by simp; omega)).2, ?_⟩
      have := (hz (s + 1) (by simp; omega)).2
      push_cast at this
      rwa [← add_assoc] at this
    have T := tele (z - M) (2 * M) hgood
    have e : z - M + ((2 * M : ℕ) : ℂ) = z + M := by push_cast; ring
    rw [e] at T
    rw [← Finset.add_sum_erase _ _ (show M ∈ Finset.range (2 * M) by simp; omega)] at T
    have e2 : z - M + (M : ℕ) = z := by ring
    rw [e2] at T
    simp only [hG]
    linear_combination -T
  have hhlim : Filter.Tendsto hh (nhdsWithin 0 {0}ᶜ) (nhds (G 0)) :=
    (hGc.tendsto.mono_left nhdsWithin_le_nhds).congr' hGeq
  have hlim2 : Filter.Tendsto (fun z => z ^ (J + 1) * hh z) (nhdsWithin 0 {0}ᶜ)
      (nhds (0 ^ (J + 1) * G 0)) :=
    (((by fun_prop : Continuous fun z : ℂ => z ^ (J + 1)).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds).mul hhlim
  have hlim1 : Filter.Tendsto (fun z => z ^ (J + 1) * hh z) (nhdsWithin 0 {0}ᶜ)
      (nhds (q 0)) := by
    refine hqlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hq z hz).symm
  have := tendsto_nhds_unique hlim1 hlim2
  simp at this
  exact hq0 this

end TuriMath.HolderTheorem
