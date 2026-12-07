module

public import Erdos655.PdZ.Algebra

@[expose] public section

open Finset EuclideanGeometry Polynomial

namespace Erdos655.PdZ2

/-!
# PdZ2: parametrisation of the conic (B4, B5)

Fix `z₀ ∈ Z`. Along the ray `z₀ + λ (1, t)`, `f = λ (L(t) + λ Q(t))`. The second root
`λ = -L(t)/Q(t)` gives the point `par f z₀ t` of the conic.
-/

/-- `Q(t) = q(1, t)`, with `q` the quadratic part of `f`. -/
noncomputable def Qpol (f : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  C (c20 f) + C (c11 f) * X + C (c02 f) * X ^ 2

/-- `L(t) = ∇f(z₀) · (1, t)`. -/
noncomputable def Lpol (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) : ℝ[X] :=
  C (gx f z₀) + C (gy f z₀) * X

/-- The rational parametrisation `t ↦ z₀ - (L(t)/Q(t)) (1, t)`. -/
noncomputable def par (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) (t : ℝ) : ℝ² :=
  z₀ - ((Lpol f z₀).eval t / (Qpol f).eval t) • mk2 1 t

/-- Slope of the line from `z₀` to `z`. -/
noncomputable def slope (z₀ z : ℝ²) : ℝ := (z 1 - z₀ 1) / (z 0 - z₀ 0)

/-- Parameters where `par` is defined and differs from `z₀`. -/
def Dom (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) : Set ℝ :=
  {t | (Qpol f).eval t ≠ 0 ∧ (Lpol f z₀).eval t ≠ 0}

/-- Incidence of the grid point `x = (a, c)` with the curve `γ = (b, d)`:
`|φ(a) φ(b)| = |φ(c) φ(d)|`. -/
def Inc (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) (x γ : ℝ × ℝ) : Prop :=
  dist (par f z₀ x.1) (par f z₀ γ.1) = dist (par f z₀ x.2) (par f z₀ γ.2)

noncomputable instance (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) (x γ : ℝ × ℝ) :
    Decidable (Inc f z₀ x γ) := Classical.dec _

lemma Qpol_eval (f : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (Qpol f).eval t = c20 f + c11 f * t + c02 f * t ^ 2 := by simp [Qpol]

lemma Lpol_eval (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) (t : ℝ) :
    (Lpol f z₀).eval t = gx f z₀ + gy f z₀ * t := by simp [Lpol]

lemma Qpol_natDegree_le (f : MvPolynomial (Fin 2) ℝ) : (Qpol f).natDegree ≤ 2 := by
  unfold Qpol; compute_degree

lemma fv_ray {f : MvPolynomial (Fin 2) ℝ} (hdeg : f.totalDegree ≤ 2) (z₀ : ℝ²) (μ t : ℝ) :
    fv f (z₀ + μ • mk2 1 t) = fv f z₀ + μ * (Lpol f z₀).eval t + μ ^ 2 * (Qpol f).eval t := by
  rw [fv_line hdeg, Qpol_eval, Lpol_eval]
  simp only [qf, mk2_apply0, mk2_apply1]
  ring

lemma par_apply0 (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) (t : ℝ) :
    par f z₀ t 0 = z₀ 0 - (Lpol f z₀).eval t / (Qpol f).eval t := by
  simp [par]

lemma par_apply1 (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) (t : ℝ) :
    par f z₀ t 1 = z₀ 1 - (Lpol f z₀).eval t / (Qpol f).eval t * t := by
  simp [par]

lemma par_eq (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) (t : ℝ) :
    par f z₀ t = z₀ + (-((Lpol f z₀).eval t / (Qpol f).eval t)) • mk2 1 t := by
  rw [par, neg_smul, sub_eq_add_neg]

/-! ## B4 -/

/-- **B4.** -/
lemma par_mem {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) {t : ℝ} (ht : t ∈ Dom f z₀) : par f z₀ t ∈ polyZeroSet f := by
  have hQ : (Qpol f).eval t ≠ 0 := ht.1
  show fv f (par f z₀ t) = 0
  rw [par_eq, fv_ray hf.deg, show fv f z₀ = 0 from hz₀]
  have hL : (Lpol f z₀).eval t / (Qpol f).eval t * (Qpol f).eval t = (Lpol f z₀).eval t :=
    div_mul_cancel₀ _ hQ
  linear_combination ((Lpol f z₀).eval t / (Qpol f).eval t) * hL

/-- **B4.** -/
lemma par_injOn (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) : Set.InjOn (par f z₀) (Dom f z₀) := by
  intro t ht t' ht' h
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [par_apply0, par_apply1] at h0 h1
  have hlam : (Lpol f z₀).eval t / (Qpol f).eval t ≠ 0 := div_ne_zero ht.2 ht.1
  have e : (Lpol f z₀).eval t / (Qpol f).eval t = (Lpol f z₀).eval t' / (Qpol f).eval t' := by
    linarith
  rw [← e] at h1
  have : (Lpol f z₀).eval t / (Qpol f).eval t * (t - t') = 0 := by linear_combination -h1
  have := (mul_eq_zero.mp this).resolve_left hlam
  linarith

lemma par_ne {f : MvPolynomial (Fin 2) ℝ} {z₀ : ℝ²} {t : ℝ} (ht : t ∈ Dom f z₀) :
    par f z₀ t ≠ z₀ := by
  intro h
  have h0 := congrArg (fun p : ℝ² => p 0) h
  simp only [par_apply0] at h0
  have : (Lpol f z₀).eval t / (Qpol f).eval t = 0 := by linarith
  exact div_ne_zero ht.2 ht.1 this

lemma Qpol_ne_zero {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) : Qpol f ≠ 0 := by
  intro hQ
  have e : ∀ t : ℝ, c20 f + c11 f * t + c02 f * t ^ 2 = 0 := fun t => by
    rw [← Qpol_eval, hQ, eval_zero]
  have q0 := e 0
  have q1 := e 1
  have q2 := e (-1)
  norm_num at q0 q1 q2
  have h20 : c20 f = 0 := by linarith
  have h11 : c11 f = 0 := by linarith
  have h02 : c02 f = 0 := by linarith
  have hqf : ∀ v, qf f v = 0 := fun v => by simp [qf, h20, h11, h02]
  have hz : fv f z₀ = 0 := hz₀
  apply hf.noLine
  by_cases hg : gx f z₀ = 0 ∧ gy f z₀ = 0
  · refine containsLine_of_forall z₀ (mk2 1 0)
      (fun h => by simpa using congrArg (fun p : ℝ² => p 0) h) (fun μ => ?_)
    show fv f _ = 0
    rw [fv_line hf.deg, hqf, hg.1, hg.2, hz]; ring
  · refine containsLine_of_forall z₀ (mk2 (-gy f z₀) (gx f z₀)) (fun h => hg ?_) (fun μ => ?_)
    · have h0 := congrArg (fun p : ℝ² => p 0) h
      have h1 := congrArg (fun p : ℝ² => p 1) h
      simp at h0 h1
      exact ⟨h1, h0⟩
    · show fv f _ = 0
      rw [fv_line hf.deg, hqf, hz]; simp only [mk2_apply0, mk2_apply1]; ring

lemma Lpol_ne_zero {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) (hZ2 : ∃ z ∈ polyZeroSet f, z ≠ z₀) : Lpol f z₀ ≠ 0 := by
  intro hL
  obtain ⟨z, hz, hzz₀⟩ := hZ2
  have e : ∀ t : ℝ, gx f z₀ + gy f z₀ * t = 0 := fun t => by rw [← Lpol_eval, hL, eval_zero]
  have hgx : gx f z₀ = 0 := by simpa using e 0
  have hgy : gy f z₀ = 0 := by
    have := e 1; rw [mul_one, hgx, zero_add] at this; exact this
  have hz0 : fv f z₀ = 0 := hz₀
  have hzq : qf f (z - z₀) = 0 := by
    have h1 : fv f (z₀ + (1 : ℝ) • (z - z₀)) = 0 := by
      rw [show z₀ + (1 : ℝ) • (z - z₀) = z by simp]; exact hz
    rw [fv_line hf.deg, hgx, hgy, hz0] at h1
    simpa using h1
  apply hf.noLine
  refine containsLine_of_forall z₀ (z - z₀) (sub_ne_zero.mpr hzz₀) (fun μ => ?_)
  show fv f _ = 0
  rw [fv_line hf.deg, hgx, hgy, hz0, hzq]; ring

lemma exists_Ioi_subset_Dom {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) (hZ2 : ∃ z ∈ polyZeroSet f, z ≠ z₀) :
    ∃ M : ℝ, ∀ t, M < t → t ∈ Dom f z₀ := by
  classical
  have hP : Qpol f * Lpol f z₀ ≠ 0 :=
    mul_ne_zero (Qpol_ne_zero hf hz₀) (Lpol_ne_zero hf hz₀ hZ2)
  obtain ⟨M, hM⟩ := ((Qpol f * Lpol f z₀).roots.toFinset).bddAbove
  refine ⟨M, fun t ht => ?_⟩
  by_contra hD
  have hD' : ¬ ((Qpol f).eval t ≠ 0 ∧ (Lpol f z₀).eval t ≠ 0) := hD
  have hroot : (Qpol f * Lpol f z₀).eval t = 0 := by
    rw [eval_mul]
    by_cases hq : (Qpol f).eval t = 0
    · rw [hq, zero_mul]
    · have : (Lpol f z₀).eval t = 0 := by
        by_contra hl; exact hD' ⟨hq, hl⟩
      rw [this, mul_zero]
  have hmem : t ∈ (Qpol f * Lpol f z₀).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP]; exact hroot
  exact absurd (hM (Finset.mem_coe.mpr hmem)) (not_le.mpr ht)

lemma card_image_par (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) {s : Finset ℝ}
    (hs : (s : Set ℝ) ⊆ Dom f z₀) : (s.image (par f z₀)).card = s.card :=
  Finset.card_image_of_injOn ((par_injOn f z₀).mono hs)

lemma exists_five_reals (M : ℝ) : ∃ s : Finset ℝ, s.card = 5 ∧ ∀ t ∈ s, M < t := by
  classical
  refine ⟨(Finset.range 5).image (fun k : ℕ => M + 1 + k), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  · intro t ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

/-- A conic with two points has five. -/
lemma exists_five_points {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) (hZ2 : ∃ z ∈ polyZeroSet f, z ≠ z₀) :
    ∃ T : Finset ℝ², 5 ≤ T.card ∧ (T : Set ℝ²) ⊆ polyZeroSet f := by
  classical
  obtain ⟨M, hM⟩ := exists_Ioi_subset_Dom hf hz₀ hZ2
  obtain ⟨s, hs, hsM⟩ := exists_five_reals M
  have hsD : (s : Set ℝ) ⊆ Dom f z₀ := fun t ht => hM t (hsM t ht)
  refine ⟨s.image (par f z₀), by rw [card_image_par f z₀ hsD, hs], ?_⟩
  intro q hq
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
  exact par_mem hf hz₀ (hsD ht)

/-- **B4.** -/
lemma par_slope {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ z : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) (hz : z ∈ polyZeroSet f) (h0 : z 0 ≠ z₀ 0) :
    slope z₀ z ∈ Dom f z₀ ∧ par f z₀ (slope z₀ z) = z := by
  have hμ0 : z 0 - z₀ 0 ≠ 0 := sub_ne_zero.mpr h0
  have hz_eq : z = z₀ + (z 0 - z₀ 0) • mk2 1 (slope z₀ z) := by
    apply pt_ext
    · simp
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk2_apply1, slope]
      have key := div_mul_cancel₀ (z 1 - z₀ 1) hμ0
      linear_combination (-1 : ℝ) * key
  have hfz : fv f (z₀ + (z 0 - z₀ 0) • mk2 1 (slope z₀ z)) = 0 := by rw [← hz_eq]; exact hz
  rw [fv_ray hf.deg, show fv f z₀ = 0 from hz₀] at hfz
  have hLQ : (Lpol f z₀).eval (slope z₀ z) + (z 0 - z₀ 0) * (Qpol f).eval (slope z₀ z) = 0 := by
    have : (z 0 - z₀ 0) * ((Lpol f z₀).eval (slope z₀ z)
        + (z 0 - z₀ 0) * (Qpol f).eval (slope z₀ z)) = 0 := by linear_combination hfz
    exact (mul_eq_zero.mp this).resolve_left hμ0
  have hQ0 : (Qpol f).eval (slope z₀ z) ≠ 0 := by
    intro hQ0
    have hL0 : (Lpol f z₀).eval (slope z₀ z) = 0 := by
      rw [hQ0, mul_zero, add_zero] at hLQ; exact hLQ
    apply hf.noLine
    refine containsLine_of_forall z₀ (mk2 1 (slope z₀ z))
      (fun h => by simpa using congrArg (fun p : ℝ² => p 0) h) (fun ν => ?_)
    show fv f _ = 0
    rw [fv_ray hf.deg, hL0, hQ0, show fv f z₀ = 0 from hz₀]; ring
  have hL0 : (Lpol f z₀).eval (slope z₀ z) ≠ 0 := by
    intro hL0; rw [hL0, zero_add] at hLQ
    exact hQ0 ((mul_eq_zero.mp hLQ).resolve_left hμ0)
  refine ⟨⟨hQ0, hL0⟩, ?_⟩
  have hdiv : (Lpol f z₀).eval (slope z₀ z) / (Qpol f).eval (slope z₀ z) = -(z 0 - z₀ 0) := by
    rw [div_eq_iff hQ0]; linarith
  conv_rhs => rw [hz_eq]
  rw [par, hdiv, neg_smul, sub_neg_eq_add]

/-- **B4.** -/
lemma vertical_le_one {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) {T : Finset ℝ²}
    (hT : ∀ z ∈ T, z ∈ polyZeroSet f ∧ z ≠ z₀ ∧ z 0 = z₀ 0) : T.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  obtain ⟨haZ, haz, ha0⟩ := hT a ha
  obtain ⟨hbZ, hbz, hb0⟩ := hT b hb
  exact hf.det3_ne_zero hz₀ haZ hbZ (Ne.symm haz) (Ne.symm hbz) hab
    (by unfold det3; rw [ha0, hb0]; ring)

/-! ## B5 -/

/-- Numerator of `|par t - p|²`. -/
noncomputable def Npol (f : MvPolynomial (Fin 2) ℝ) (z₀ p : ℝ²) : ℝ[X] :=
  (C (z₀ 0 - p 0) * Qpol f - Lpol f z₀) ^ 2 + (C (z₀ 1 - p 1) * Qpol f - X * Lpol f z₀) ^ 2

/-- **B5.** -/
lemma Npol_natDegree_le (f : MvPolynomial (Fin 2) ℝ) (z₀ p : ℝ²) :
    (Npol f z₀ p).natDegree ≤ 4 := by
  unfold Npol Qpol Lpol; compute_degree

/-- **B5.** -/
lemma dist_par_sq (f : MvPolynomial (Fin 2) ℝ) (z₀ p : ℝ²) {t : ℝ}
    (ht : (Qpol f).eval t ≠ 0) :
    dist (par f z₀ t) p ^ 2 = (Npol f z₀ p).eval t / (Qpol f).eval t ^ 2 := by
  rw [dist_sq, par_apply0, par_apply1, eq_div_iff (pow_ne_zero 2 ht)]
  simp only [Npol, eval_add, eval_pow, eval_sub, eval_mul, eval_C, eval_X]
  have hL := div_mul_cancel₀ ((Lpol f z₀).eval t) ht
  set r := (Lpol f z₀).eval t / (Qpol f).eval t
  linear_combination (-(2 * (z₀ 0 - p 0) * (Qpol f).eval t - r * (Qpol f).eval t
      - (Lpol f z₀).eval t) - t * (2 * (z₀ 1 - p 1) * (Qpol f).eval t
      - t * (r * (Qpol f).eval t) - t * (Lpol f z₀).eval t)) * hL

end Erdos655.PdZ2
