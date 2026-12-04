import Theorems.HolderTheorem.LemmaM
import Theorems.HolderTheorem.Wpoly

namespace TuriMath.HolderTheorem

noncomputable def coefHom : Pol →+* Polynomial (MvPolynomial ℕ Pol) :=
  Polynomial.C.comp MvPolynomial.C

noncomputable def Theta (n : ℕ) : DRing n →+* Polynomial (MvPolynomial ℕ Pol) :=
  MvPolynomial.eval₂Hom coefHom (fun i => Polynomial.X *
    Polynomial.C (MvPolynomial.map (algebraMap ℂ Pol) (Wpoly (n - i.val))))

lemma Theta_C (n : ℕ) (f : Pol) :
    Theta n (MvPolynomial.C f) = Polynomial.C (MvPolynomial.C f) := by
  simp [Theta, coefHom]

lemma Theta_X (n : ℕ) (i : Fin (n + 1)) :
    Theta n (MvPolynomial.X i) = Polynomial.X *
      Polynomial.C (MvPolynomial.map (algebraMap ℂ Pol) (Wpoly (n - i.val))) := by
  simp [Theta]

noncomputable def evB (x : ℂ) (v : ℕ → ℂ) : MvPolynomial ℕ Pol →+* ℂ :=
  (MvPolynomial.eval v).comp (MvPolynomial.map (Polynomial.evalRingHom x))

noncomputable def evBB (x t₀ : ℂ) (v : ℕ → ℂ) : Polynomial (MvPolynomial ℕ Pol) →+* ℂ :=
  Polynomial.eval₂RingHom (evB x v) t₀

lemma map_map_alg (x : ℂ) (W : MvPolynomial ℕ ℂ) :
    MvPolynomial.map (Polynomial.evalRingHom x) (MvPolynomial.map (algebraMap ℂ Pol) W) = W := by
  rw [MvPolynomial.map_map]
  have : (Polynomial.evalRingHom x).comp (algebraMap ℂ Pol) = RingHom.id ℂ := by
    ext; simp
  rw [this, MvPolynomial.map_id]

lemma evBB_Theta (n : ℕ) (x t₀ : ℂ) (v : ℕ → ℂ) (P : DRing n) :
    evBB x t₀ v (Theta n P) = MvPolynomial.eval
      (fun i : Fin (n + 1) => t₀ * MvPolynomial.eval v (Wpoly (n - i.val)))
      (MvPolynomial.map (Polynomial.evalRingHom x) P) := by
  have : (evBB x t₀ v).comp (Theta n) = (MvPolynomial.eval
      (fun i : Fin (n + 1) => t₀ * MvPolynomial.eval v (Wpoly (n - i.val)))).comp
      (MvPolynomial.map (Polynomial.evalRingHom x)) := by
    apply MvPolynomial.ringHom_ext
    · intro f
      simp [evBB, evB, Theta_C]
    · intro i
      simp only [evBB, evB, Theta_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.comp_apply, map_map_alg]
      simp
  exact RingHom.congr_fun this P

lemma Theta_inj (n : ℕ) (P : DRing n) (h : Theta n P = 0) : P = 0 := by
  have key : ∀ x : ℂ, MvPolynomial.map (Polynomial.evalRingHom x)
      (MvPolynomial.X (Fin.last n) * P) = 0 := by
    intro x
    apply MvPolynomial.funext
    intro y
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, map_zero]
    by_cases hy : y (Fin.last n) = 0
    · simp [hy]
    · set t₀ := y (Fin.last n) with ht₀
      let w : ℕ → ℂ := fun k => if hk : k ≤ n then y ⟨n - k, by omega⟩ / t₀ else 0
      obtain ⟨v, hv⟩ := Wpoly_surj n w
      have hy' : (fun i : Fin (n + 1) => t₀ * MvPolynomial.eval v (Wpoly (n - i.val))) = y := by
        funext i
        by_cases hi : n - i.val = 0
        · have : i = Fin.last n := by ext; simp; omega
          rw [hi, Wpoly_zero, this]; simp [ht₀]
        · rw [hv _ (by omega) (by omega)]
          simp only [w]
          rw [dif_pos (by omega : n - i.val ≤ n)]
          have : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := by ext; simp; omega
          rw [this]; field_simp
      have := evBB_Theta n x t₀ v P
      rw [h, hy', map_zero] at this
      rw [← this, mul_zero]
  have h2 : MvPolynomial.X (Fin.last n) * P = 0 := by
    refine MvPolynomial.ext _ _ (fun m => ?_)
    rw [MvPolynomial.coeff_zero]
    apply Polynomial.funext
    intro x
    have := MvPolynomial.ext_iff.mp (key x) m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
    simpa using this
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (MvPolynomial.X_ne_zero _)
  · exact h3


noncomputable def evZB (z : ℂ) :
    Polynomial (MvPolynomial ℕ Pol) →+* Polynomial (MvPolynomial ℕ ℂ) :=
  Polynomial.mapRingHom (MvPolynomial.map (Polynomial.evalRingHom z))

noncomputable def scaleZ (z : ℂ) :
    Polynomial (MvPolynomial ℕ ℂ) →+* Polynomial (MvPolynomial ℕ ℂ) :=
  Polynomial.compRingHom (Polynomial.C (MvPolynomial.C z) * Polynomial.X)

lemma tau_C (z : ℂ) (a : ℂ) : tau z (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [tau, tauA]

lemma map_map_C (x : ℂ) (W : MvPolynomial ℕ ℂ) :
    MvPolynomial.map (Polynomial.evalRingHom x) (MvPolynomial.map (Polynomial.C) W) = W :=
  map_map_alg x W

lemma sigma_X_lt (n : ℕ) (i : Fin (n + 1)) (hi : i.val < n) :
    sigmaZ n (MvPolynomial.X i) = MvPolynomial.C Polynomial.X * MvPolynomial.X i +
      MvPolynomial.C (((n - i.val : ℕ) : Pol)) * MvPolynomial.X ⟨i.val + 1, by omega⟩ := by
  simp [sigmaZ, hi]

lemma sigma_X_last (n : ℕ) (i : Fin (n + 1)) (hi : ¬ i.val < n) :
    sigmaZ n (MvPolynomial.X i) = MvPolynomial.C Polynomial.X * MvPolynomial.X i := by
  simp [sigmaZ, hi]

lemma key_identity (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (evZB z).comp ((Theta n).comp (sigmaZ n)) =
      (scaleZ z).comp ((Polynomial.mapRingHom (tau z)).comp
        ((evZB (z + 1)).comp (Theta n))) := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp [sigmaZ, Theta_C, evZB, scaleZ, tau_C]
  · intro i
    by_cases hi : i.val < n
    · have e1 : n - (i.val + 1) = n - i.val - 1 := by omega
      simp only [RingHom.comp_apply, sigma_X_lt n i hi, map_add, map_mul, Theta_C, Theta_X, evZB,
        scaleZ, Polynomial.coe_mapRingHom, Polynomial.coe_compRingHom_apply, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_add, Polynomial.mul_comp,
        Polynomial.X_comp, Polynomial.C_comp, Polynomial.add_comp, Polynomial.map_natCast,
        MvPolynomial.map_C, Polynomial.eval_C, e1, map_map_C, map_map_alg, Wpoly_tau z hz,
        Polynomial.coe_evalRingHom, Polynomial.eval_X, map_natCast]
      have hk : (((n - i.val : ℕ)) : Polynomial (MvPolynomial ℕ ℂ)) =
          Polynomial.C (MvPolynomial.C (σ := ℕ) z) *
            Polynomial.C (MvPolynomial.C (σ := ℕ) (((n - i.val : ℕ) : ℂ) / z)) := by
        rw [← map_mul, ← map_mul]
        have : z * (((n - i.val : ℕ) : ℂ) / z) = ((n - i.val : ℕ) : ℂ) := by field_simp
        rw [this, map_natCast, map_natCast]
      rw [hk]
      ring
    · have e0 : n - i.val = 0 := by omega
      simp [sigma_X_last n i hi, Theta_C, Theta_X, evZB, scaleZ, e0, Wpoly_tau z hz, Wpoly_zero]


lemma coeff_identity (n : ℕ) (c : Pol) (d : ℕ) (P : DRing n)
    (h : MvPolynomial.C c * sigmaZ n P =
      MvPolynomial.C (Polynomial.X ^ d * c.comp (Polynomial.X + 1)) * P)
    (z : ℂ) (hz : z ≠ 0) (j : ℕ) :
    MvPolynomial.C (c.eval z * z ^ j) *
        tau z (MvPolynomial.map (Polynomial.evalRingHom (z + 1)) ((Theta n P).coeff j)) =
      MvPolynomial.C (z ^ d * c.eval (z + 1)) *
        MvPolynomial.map (Polynomial.evalRingHom z) ((Theta n P).coeff j) := by
  have h1 : (evZB z) (Theta n (MvPolynomial.C c * sigmaZ n P)) =
      (evZB z) (Theta n (MvPolynomial.C (Polynomial.X ^ d * c.comp (Polynomial.X + 1)) * P)) :=
    congrArg (fun q => (evZB z) (Theta n q)) h
  have hk := RingHom.congr_fun (key_identity n z hz) P
  simp only [RingHom.comp_apply] at hk
  have e1 : (evZB z) (Theta n (MvPolynomial.C (Polynomial.X ^ d * c.comp (Polynomial.X + 1)))) =
      Polynomial.C (MvPolynomial.C (z ^ d * c.eval (z + 1))) := by
    simp [Theta_C, evZB]
  have e2 : (evZB z) (Theta n (MvPolynomial.C c)) =
      Polynomial.C (MvPolynomial.C (c.eval z)) := by
    simp [Theta_C, evZB]
  rw [map_mul (Theta n), map_mul (Theta n), map_mul (evZB z), map_mul (evZB z), e1, e2, hk] at h1
  have h2 := congrArg (fun q => q.coeff j) h1
  simp only [Polynomial.coeff_C_mul, scaleZ, Polynomial.coe_compRingHom_apply,
    Polynomial.comp_C_mul_X_coeff, Polynomial.coe_mapRingHom, Polynomial.coeff_map, evZB] at h2
  rw [map_mul (MvPolynomial.C (σ := ℕ)) (c.eval z) (z ^ j), map_pow]
  linear_combination h2


lemma Theta_Xlast (n : ℕ) : Theta n (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
  simp [Theta_X, Wpoly_zero]

/-- Invariant elements of `ℂ[X][Z₀,…,Zₙ]` under `σ` (up to `c`, `X^d`) are `κ c Z_n^d`. -/
theorem S2 (n : ℕ) (c : Pol) (hc : c ≠ 0) (d : ℕ) (P : DRing n) (hP : P ≠ 0)
    (h : MvPolynomial.C c * sigmaZ n P =
      MvPolynomial.C (Polynomial.X ^ d * c.comp (Polynomial.X + 1)) * P) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      P = MvPolynomial.C (Polynomial.C κ * c) * MvPolynomial.X (Fin.last n) ^ d := by
  have hΘ : Theta n P ≠ 0 := fun h0 => hP (Theta_inj n P h0)
  have hM : ∀ j, (Theta n P).coeff j ≠ 0 → j = d ∧ ∃ κ : ℂ,
      (Theta n P).coeff j = MvPolynomial.C (Polynomial.C κ * c) := fun j hj =>
    lemmaM c hc j d _ hj (fun z hz => coeff_identity n c d P h z hz j)
  obtain ⟨j₀, hj₀⟩ : ∃ j, (Theta n P).coeff j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hΘ (Polynomial.ext (fun j => by simp [hcon j]))
  obtain ⟨hjd, κ, hκ⟩ := hM j₀ hj₀
  subst hjd
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    apply hj₀
    rw [hκ]; simp
  refine ⟨κ, hκ0, ?_⟩
  have hTP : Theta n P = Polynomial.C (MvPolynomial.C (Polynomial.C κ * c)) * Polynomial.X ^ j₀ := by
    refine Polynomial.ext (fun j => ?_)
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hj
    · subst hj; exact hκ
    · by_contra hne
      exact hj (hM j (fun h0 => hne (by rw [h0])) |>.1)
  have : P - MvPolynomial.C (Polynomial.C κ * c) * MvPolynomial.X (Fin.last n) ^ j₀ = 0 := by
    apply Theta_inj
    rw [map_sub, map_mul, map_pow, Theta_C, Theta_Xlast, hTP, sub_self]
  exact sub_eq_zero.mp this

end TuriMath.HolderTheorem
