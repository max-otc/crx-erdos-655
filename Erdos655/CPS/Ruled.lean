module

public import Erdos655.CPS.Tangent
public import Erdos655.CPS.ODE

@[expose] public section

/-!
# CPS L6: local double ruling

`line_subset_of_parallel_field`: a `C¹` field `V` on an open `U`, tangent to the level sets of
`P` (`∇P · V = 0` on `U`), nonvanishing, with `DV[V] ∥ V` on `Z P ∩ U`, has every line
`z + t V(z)` (`z ∈ Z P ∩ U`) inside `Z P`. Proof: the integral curve `γ` of `V` from `z` stays in
`Z P` (`(P ∘ γ)' = ∇P · V = 0`), has `γ'' = α γ'`, hence is a segment of the line
(`line_of_accel_parallel`); the line meets `Z P` in infinitely many points.

`local_double_ruling`: after a constant change of tangent frame with `a = D²P(E₁, E₁) ≠ 0`, the
fields `V± = (-b ± √n) E₁ + a E₂` (`b = D²P(E₁,E₂)`, `n = b² - ac`) are the two asymptotic
directions. Differentiating `∇P · V ≡ 0` and `D²P(V, V) ≡ 0` along `V` gives `DV[V]` tangent with
`D²P(V, DV[V]) = -D³P(V,V,V)/2`, which is `0` on `Z P` by L5 (`P ∣ divMinors`). Since
`D²P(V₊, V₋) = -2an ≠ 0`, `DV[V] ∥ V`.

Over `RCLike 𝕜` (referee item 4): the curve is a real-time integral curve in `𝕜³`
(`restrict_scalars ℝ`), `α = (DV[V])ⱼ / Vⱼ` for a coordinate `j` with `Vⱼ ≠ 0` near the curve, and
`line_of_accel_parallelK` gives a real segment of the `𝕜`-line. Distinct parameters come from
`f'(0) = 1`: `|f t - t| ≤ t/4` separates `f (c 4⁻ⁿ)`. The square root `√n` is a `C¹` local inverse
`g` of `w ↦ w²` at `det · s₀` (`exists_local_sqrt`, `s₀² = N(z₀)`), so `N > 0` becomes
`N ≠ 0 ∧ IsSquare N`. The real statements are instances or corollaries (`ruleField` is
`ruleFieldK` with `g = √n`).
-/

open MvPolynomial Set Filter Topology

namespace Erdos655.CPS

variable {𝕜 : Type*}

/-! ### Lines from a self-parallel field -/

section Lines

variable [RCLike 𝕜]

/-- A `C¹` tangent field whose derivative along itself is parallel to itself on `Z P` has its
lines through points of `Z P` inside `Z P`. -/
theorem line_subset_of_parallel_field {P : MvPolynomial (Fin 3) 𝕜} {U : Set (Fin 3 → 𝕜)}
    (hU : IsOpen U) {V : (Fin 3 → 𝕜) → (Fin 3 → 𝕜)} (hV : ContDiffOn 𝕜 1 V U)
    (htan : ∀ x ∈ U, D1 P x (V x) = 0) (hne : ∀ x ∈ U, V x ≠ 0)
    (hpar : ∀ x ∈ zeroSet P ∩ U, ∃ c : 𝕜, fderiv 𝕜 V x (V x) = c • V x)
    {z : Fin 3 → 𝕜} (hz : z ∈ zeroSet P ∩ U) : line z (V z) ⊆ zeroSet P := by
  have hVz0 : V z ≠ 0 := hne z hz.2
  obtain ⟨j, hj⟩ : ∃ j, V z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hVz0 (funext h)
  have hVj : ContinuousOn (fun x => V x j) U :=
    (continuous_apply j).comp_continuousOn hV.continuousOn
  have hU' : IsOpen (U ∩ (fun x => V x j) ⁻¹' {0}ᶜ) :=
    hVj.isOpen_inter_preimage hU isOpen_compl_singleton
  have hzU' : z ∈ U ∩ (fun x => V x j) ⁻¹' {0}ᶜ := ⟨hz.2, hj⟩
  have hVz : ContDiffAt ℝ 1 V z := (hV.contDiffAt (hU.mem_nhds hz.2)).restrict_scalars ℝ
  obtain ⟨γ, hγ0, ε, hε, hγ⟩ :=
    hVz.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hγ' : ∀ t : ℝ, |t| < ε → HasDerivAt γ (V (γ t)) t := fun t ht =>
    hγ t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hcont0 : ContinuousAt γ 0 := (hγ' 0 (by rw [abs_zero]; exact hε)).continuousAt
  have hpre : γ ⁻¹' (U ∩ (fun x => V x j) ⁻¹' {0}ᶜ) ∈ 𝓝 (0 : ℝ) :=
    hcont0.preimage_mem_nhds (by rw [hγ0]; exact hU'.mem_nhds hzU')
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ρ / 2) (ε / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) (by linarith)
  have hδε : δ < ε := by rw [hδdef]; exact (min_le_right _ _).trans_lt (by linarith)
  have hδρ : δ < ρ := by rw [hδdef]; exact (min_le_left _ _).trans_lt (by linarith)
  have hIcc : ∀ t ∈ Icc (0 : ℝ) δ, |t| < ε ∧ γ t ∈ U ∧ V (γ t) j ≠ 0 := fun t ht => by
    have habs : |t| ≤ δ := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hm := hball (show t ∈ Metric.ball (0 : ℝ) ρ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
    exact ⟨by linarith, hm.1, hm.2⟩
  -- the curve stays in `Z P`
  have hP : ∀ t ∈ Icc (0 : ℝ) δ, eval (γ t) P = 0 := by
    have hderiv : ∀ t ∈ Icc (0 : ℝ) δ, HasDerivAt (fun s => eval (γ s) P) 0 t := by
      intro t ht
      have h1 : HasDerivAt (fun s => eval (γ s) P) (gradL P (γ t) (V (γ t))) t :=
        ((hasFDerivAt_eval P (γ t)).restrictScalars ℝ).comp_hasDerivAt t (hγ' t (hIcc t ht).1)
      rw [gradL_apply, htan _ (hIcc t ht).2.1] at h1
      exact h1
    have hc : ContinuousOn (fun s => eval (γ s) P) (Icc 0 δ) := fun t ht =>
      (hderiv t ht).continuousAt.continuousWithinAt
    have hconst := constant_of_has_deriv_right_zero hc
      (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    intro t ht
    rw [hconst t ht, hγ0]
    exact hz.1
  -- acceleration parallel to velocity
  have hVdiff : ∀ x ∈ U, HasFDerivAt V (fderiv 𝕜 V x) x := fun x hx =>
    ((hV.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hacc : ∀ t ∈ Icc (0 : ℝ) δ,
      HasDerivAt (fun s => V (γ s)) (fderiv 𝕜 V (γ t) (V (γ t))) t := fun t ht =>
    ((hVdiff _ (hIcc t ht).2.1).restrictScalars ℝ).comp_hasDerivAt t (hγ' t (hIcc t ht).1)
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ → 𝕜, α = fun t =>
      fderiv 𝕜 V (γ t) (V (γ t)) j / V (γ t) j := ⟨_, rfl⟩
  have hαeq : ∀ t ∈ Icc (0 : ℝ) δ, fderiv 𝕜 V (γ t) (V (γ t)) = α t • V (γ t) := by
    intro t ht
    obtain ⟨c, hc⟩ := hpar (γ t) ⟨hP t ht, (hIcc t ht).2.1⟩
    have hα : α t = c := by
      rw [hαdef]
      simp only [hc, Pi.smul_apply, smul_eq_mul]
      exact mul_div_cancel_right₀ c (hIcc t ht).2.2
    rw [hα, hc]
  have hγc : ContinuousOn γ (Icc 0 δ) := fun t ht =>
    (hγ' t (hIcc t ht).1).continuousAt.continuousWithinAt
  have hmaps : MapsTo γ (Icc 0 δ) U := fun t ht => (hIcc t ht).2.1
  have hVc : ContinuousOn (fun t => V (γ t)) (Icc 0 δ) := hV.continuousOn.comp hγc hmaps
  have hfdc : ContinuousOn (fun t => fderiv 𝕜 V (γ t)) (Icc 0 δ) :=
    (hV.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγc hmaps
  have hwc : ContinuousOn (fun t => fderiv 𝕜 V (γ t) (V (γ t))) (Icc 0 δ) := hfdc.clm_apply hVc
  have hαc : ContinuousOn α (Icc 0 δ) := by
    rw [hαdef]
    exact ((continuous_apply j).comp_continuousOn hwc).div
      ((continuous_apply j).comp_continuousOn hVc) fun t ht => (hIcc t ht).2.2
  have hline := line_of_accel_parallelK (γ := γ) (γ' := fun t => V (γ t)) (α := α) (a := 0)
    (b := δ) (fun t ht => hγ' t (hIcc t ht).1)
    (fun t ht => (hacc t ht).congr_deriv (hαeq t ht)) hαc
  -- the curve as a parameter `f` on the line
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → 𝕜, f = fun t => (γ t j - z j) / V z j := ⟨_, rfl⟩
  have hfγ : ∀ t ∈ Icc (0 : ℝ) δ, γ t = z + f t • V z := by
    intro t ht
    obtain ⟨s, hs⟩ := hline t ht
    simp only [hγ0] at hs
    have hs' : f t = s := by
      rw [hfdef]
      show (γ t j - z j) / V z j = s
      rw [← hs]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      exact mul_div_cancel_right₀ s hj
    rw [hs', hs]
  have hroot : ∀ t ∈ Icc (0 : ℝ) δ, (restrictLine P z (V z)).IsRoot (f t) := by
    intro t ht
    rw [Polynomial.IsRoot, eval_restrictLine, ← hfγ t ht]
    exact hP t ht
  -- `f' (0) = 1`, so `|f t - t| ≤ t / 4` near `0`
  have hf0 : f 0 = 0 := by rw [hfdef]; simp [hγ0]
  have hfd : HasDerivAt f 1 0 := by
    have h1 : HasDerivAt (fun t => γ t j) (V (γ 0) j) 0 :=
      hasDerivAt_pi.1 (hγ' 0 (by rw [abs_zero]; exact hε)) j
    have h2 := (h1.sub_const (z j)).div_const (V z j)
    rw [hγ0, div_self hj] at h2
    rw [hfdef]
    exact h2
  obtain ⟨η, hη, hηb⟩ : ∃ η > 0, ∀ t : ℝ, |t| < η → ‖f t - t‖ ≤ 1 / 4 * |t| := by
    have h := (hasDerivAt_iff_isLittleO.1 hfd).def (show (0 : ℝ) < 1 / 4 by norm_num)
    obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨η, hη, fun t ht => ?_⟩
    have h' := hηb (show dist t 0 < η by rwa [Real.dist_eq, sub_zero])
    rw [hf0, sub_zero, sub_zero, RCLike.real_smul_eq_coe_mul, mul_one, Real.norm_eq_abs] at h'
    exact h'
  -- the parameters `f (c 4⁻ⁿ)` are distinct roots
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min δ (η / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact lt_min hδ0 (by linarith)
  have htn : ∀ n : ℕ, c / 4 ^ n ∈ Icc (0 : ℝ) δ ∧ |c / 4 ^ n| < η ∧ 0 < c / 4 ^ n := by
    intro n
    have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have hpos : 0 < c / 4 ^ n := div_pos hc0 (by positivity)
    have hle : c / 4 ^ n ≤ c := div_le_self hc0.le h4
    have hcδ : c ≤ δ := by rw [hcdef]; exact min_le_left _ _
    have hcη : c ≤ η / 2 := by rw [hcdef]; exact min_le_right _ _
    refine ⟨⟨hpos.le, hle.trans hcδ⟩, ?_, hpos⟩
    rw [abs_of_pos hpos]
    linarith
  have key : ∀ m n : ℕ, m < n → f (c / 4 ^ m) ≠ f (c / 4 ^ n) := by
    intro m n hlt heq
    have hb4 : c / 4 ^ n ≤ c / 4 ^ m / 4 := by
      rw [div_div, ← pow_succ]
      exact div_le_div_of_nonneg_left hc0.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hlt)
    have hb0 : 0 < c / 4 ^ n := (htn n).2.2
    have hfa := hηb _ (htn m).2.1
    have hfb := hηb _ (htn n).2.1
    rw [abs_of_pos (htn m).2.2] at hfa
    rw [abs_of_pos hb0] at hfb
    have hab : ‖((c / 4 ^ m - c / 4 ^ n : ℝ) : 𝕜)‖ ≤
        1 / 4 * (c / 4 ^ m) + 1 / 4 * (c / 4 ^ n) := by
      have he : ((c / 4 ^ m - c / 4 ^ n : ℝ) : 𝕜) =
          (f (c / 4 ^ n) - ((c / 4 ^ n : ℝ) : 𝕜)) - (f (c / 4 ^ m) - ((c / 4 ^ m : ℝ) : 𝕜)) := by
        rw [heq]
        push_cast
        ring
      rw [he]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [RCLike.norm_ofReal, abs_of_pos (by linarith)] at hab
    linarith
  have hinjf : Function.Injective fun n : ℕ => f (c / 4 ^ n) := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key m n h hmn
    · exact key n m h hmn.symm
  have hinf : {x | (restrictLine P z (V z)).IsRoot x}.Infinite :=
    Set.infinite_of_injective_forall_mem hinjf fun n => hroot _ (htn n).1
  have hzero := Polynomial.eq_zero_of_infinite_isRoot _ hinf
  rintro x ⟨s, rfl⟩
  show eval (z + s • V z) P = 0
  rw [← eval_restrictLine, hzero, Polynomial.eval_zero]

end Lines

section Algebra

variable [Field 𝕜]

/-! ### Pointwise linear algebra in the tangent plane -/

/-- In the tangent plane, `D²P(v, ·)` with `D²P(v,v) = 0` and `D²P(v,u) ≠ 0` has kernel `𝕜 v`. -/
lemma parallel_of_D2 {P : MvPolynomial (Fin 3) 𝕜} {z : Fin 3 → 𝕜}
    (hx : eval z (pderiv 0 P) ≠ 0) {v u w : Fin 3 → 𝕜} (hv : D1 P z v = 0) (hu : D1 P z u = 0)
    (hw : D1 P z w = 0) (hv0 : v ≠ 0) (hvv : D2 P z v v = 0) (hvu : D2 P z v u ≠ 0)
    (hvw : D2 P z v w = 0) : ∃ c : 𝕜, w = c • v := by
  have key : ∀ x, D1 P z x = 0 → eval z (pderiv 0 P) * D2 P z v x =
      x 1 * D2 P z v (vecEval z (tan1 P)) + x 2 * D2 P z v (vecEval z (tan2 P)) := by
    intro x hx'
    rw [← D2_smul_right P z v x (eval z (pderiv 0 P)), tangent_decomp hx', D2_add_right,
      D2_smul_right, D2_smul_right]
  have Lv := key v hv
  have Lu := key u hu
  have Lw := key w hw
  rw [hvv, mul_zero] at Lv
  rw [hvw, mul_zero] at Lw
  refine tangent_parallel hx hv hw hv0 ?_
  by_contra hdet
  have h1 : D2 P z v (vecEval z (tan1 P)) * (v 1 * w 2 - v 2 * w 1) = 0 := by
    linear_combination (-w 2) * Lv + v 2 * Lw
  have h2 : D2 P z v (vecEval z (tan2 P)) * (v 1 * w 2 - v 2 * w 1) = 0 := by
    linear_combination w 1 * Lv + (-v 1) * Lw
  have hl1 := (mul_eq_zero.1 h1).resolve_right hdet
  have hl2 := (mul_eq_zero.1 h2).resolve_right hdet
  apply hvu
  have : eval z (pderiv 0 P) * D2 P z v u = 0 := by rw [Lu, hl1, hl2]; ring
  exact (mul_eq_zero.1 this).resolve_left hx

/-- Two vectors with independent last two coordinates are linearly independent. -/
lemma pair_indep_of_det {x y : Fin 3 → 𝕜} (h : x 1 * y 2 - x 2 * y 1 ≠ 0) :
    LinearIndependent 𝕜 ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e1 := congrFun hst 1
  have e2 := congrFun hst 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2
  have hs : s * (x 1 * y 2 - x 2 * y 1) = 0 := by linear_combination y 2 * e1 - y 1 * e2
  have ht : t * (x 1 * y 2 - x 2 * y 1) = 0 := by linear_combination x 1 * e2 - x 2 * e1
  exact ⟨(mul_eq_zero.1 hs).resolve_right h, (mul_eq_zero.1 ht).resolve_right h⟩

lemma ne_zero_of_det {x y : Fin 3 → 𝕜} (h : x 1 * y 2 - x 2 * y 1 ≠ 0) : x ≠ 0 := by
  rintro rfl
  apply h
  simp

/-- `D²P` on combinations of two vectors. -/
lemma D2_bilin (Q : MvPolynomial (Fin 3) 𝕜) (z e f : Fin 3 → 𝕜) (a b c d : 𝕜) :
    D2 Q z (a • e + b • f) (c • e + d • f) =
      a * c * D2 Q z e e + (a * d + b * c) * D2 Q z e f + b * d * D2 Q z f f := by
  simp only [D2_add_left, D2_add_right, D2_smul_left, D2_smul_right]
  rw [D2_comm Q z f e]
  ring

/-! ### Frames and the asymptotic fields -/

/-- Constant-coefficient frame field `p e₁ + q e₂`. -/
noncomputable def frame (P : MvPolynomial (Fin 3) 𝕜) (p q : 𝕜) : Fin 3 → MvPolynomial (Fin 3) 𝕜 :=
  fun i => C p * tan1 P i + C q * tan2 P i

lemma vecEval_frame (P : MvPolynomial (Fin 3) 𝕜) (p q : 𝕜) (z : Fin 3 → 𝕜) :
    vecEval z (frame P p q) = p • vecEval z (tan1 P) + q • vecEval z (tan2 P) := by
  funext i
  simp only [vecEval_apply, frame, map_add, map_mul, eval_C, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]

lemma D1_frame (P : MvPolynomial (Fin 3) 𝕜) (p q : 𝕜) (z : Fin 3 → 𝕜) :
    D1 P z (vecEval z (frame P p q)) = 0 := by
  rw [vecEval_frame, D1_add, D1_smul, D1_smul, D1_tan1, D1_tan2]
  ring

lemma frame_one (P : MvPolynomial (Fin 3) 𝕜) (p q : 𝕜) (z : Fin 3 → 𝕜) :
    vecEval z (frame P p q) 1 = p * eval z (pderiv 0 P) := by
  rw [vecEval_frame]
  simp

lemma frame_two (P : MvPolynomial (Fin 3) 𝕜) (p q : 𝕜) (z : Fin 3 → 𝕜) :
    vecEval z (frame P p q) 2 = q * eval z (pderiv 0 P) := by
  rw [vecEval_frame]
  simp

lemma eval_hess2_frame (P : MvPolynomial (Fin 3) 𝕜) (p₁ q₁ p₂ q₂ : 𝕜) (z : Fin 3 → 𝕜) :
    eval z (hess2 P (frame P p₁ q₁) (frame P p₂ q₂)) =
      p₁ * p₂ * eval z (f2coef P 0) + (p₁ * q₂ + q₁ * p₂) * eval z (f2coef P 1) +
        q₁ * q₂ * eval z (f2coef P 2) := by
  rw [eval_hess2, vecEval_frame, vecEval_frame, D2_bilin, eval_f2coef_zero, eval_f2coef_one,
    eval_f2coef_two]

section Fields

variable (P : MvPolynomial (Fin 3) 𝕜) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) 𝕜)

/-- `a = D²P(E₁, E₁)`. -/
noncomputable def rA (P : MvPolynomial (Fin 3) 𝕜) (F₁ _F₂ : Fin 3 → MvPolynomial (Fin 3) 𝕜)
    (x : Fin 3 → 𝕜) : 𝕜 := eval x (hess2 P F₁ F₁)
/-- `b = D²P(E₁, E₂)`. -/
noncomputable def rB (P : MvPolynomial (Fin 3) 𝕜) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) 𝕜)
    (x : Fin 3 → 𝕜) : 𝕜 := eval x (hess2 P F₁ F₂)
/-- `c = D²P(E₂, E₂)`. -/
noncomputable def rC (P : MvPolynomial (Fin 3) 𝕜) (_F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) 𝕜)
    (x : Fin 3 → 𝕜) : 𝕜 := eval x (hess2 P F₂ F₂)
/-- `n = b² - ac`. -/
noncomputable def rN (P : MvPolynomial (Fin 3) 𝕜) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) 𝕜)
    (x : Fin 3 → 𝕜) : 𝕜 := rB P F₁ F₂ x ^ 2 - rA P F₁ F₂ x * rC P F₁ F₂ x

/-- The asymptotic field `(-b + σ g) E₁ + a E₂` (`σ = ±1`, `g² = n`). -/
noncomputable def ruleFieldK (P : MvPolynomial (Fin 3) 𝕜) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) 𝕜)
    (g : (Fin 3 → 𝕜) → 𝕜) (σ : 𝕜) (x : Fin 3 → 𝕜) : Fin 3 → 𝕜 :=
  (-rB P F₁ F₂ x + σ * g x) • vecEval x F₁ + rA P F₁ F₂ x • vecEval x F₂

lemma D1_ruleFieldK (g : (Fin 3 → 𝕜) → 𝕜) (σ : 𝕜) (x : Fin 3 → 𝕜)
    (h₁ : D1 P x (vecEval x F₁) = 0) (h₂ : D1 P x (vecEval x F₂) = 0) :
    D1 P x (ruleFieldK P F₁ F₂ g σ x) = 0 := by
  rw [ruleFieldK, D1_add, D1_smul, D1_smul, h₁, h₂]
  ring

lemma D2_ruleFieldK (g : (Fin 3 → 𝕜) → 𝕜) (σ τ : 𝕜) (x : Fin 3 → 𝕜) :
    D2 P x (ruleFieldK P F₁ F₂ g σ x) (ruleFieldK P F₁ F₂ g τ x) =
      (-rB P F₁ F₂ x + σ * g x) * (-rB P F₁ F₂ x + τ * g x) * rA P F₁ F₂ x +
        ((-rB P F₁ F₂ x + σ * g x) * rA P F₁ F₂ x +
          rA P F₁ F₂ x * (-rB P F₁ F₂ x + τ * g x)) * rB P F₁ F₂ x +
        rA P F₁ F₂ x * rA P F₁ F₂ x * rC P F₁ F₂ x := by
  rw [ruleFieldK, ruleFieldK, D2_bilin]
  simp only [rA, rB, rC, eval_hess2]

lemma D2_ruleField_selfK {g : (Fin 3 → 𝕜) → 𝕜} {σ : 𝕜} (hσ : σ ^ 2 = 1) {x : Fin 3 → 𝕜}
    (hS : g x ^ 2 = rN P F₁ F₂ x) :
    D2 P x (ruleFieldK P F₁ F₂ g σ x) (ruleFieldK P F₁ F₂ g σ x) = 0 := by
  have hS' : g x ^ 2 = rB P F₁ F₂ x ^ 2 - rA P F₁ F₂ x * rC P F₁ F₂ x := by rw [hS, rN]
  rw [D2_ruleFieldK]
  linear_combination (rA P F₁ F₂ x * g x ^ 2) * hσ + rA P F₁ F₂ x * hS'

lemma D2_ruleField_crossK {g : (Fin 3 → 𝕜) → 𝕜} {σ : 𝕜} (hσ : σ ^ 2 = 1) {x : Fin 3 → 𝕜}
    (hS : g x ^ 2 = rN P F₁ F₂ x) :
    D2 P x (ruleFieldK P F₁ F₂ g σ x) (ruleFieldK P F₁ F₂ g (-σ) x) =
      -2 * rA P F₁ F₂ x * rN P F₁ F₂ x := by
  have hS' : g x ^ 2 = rB P F₁ F₂ x ^ 2 - rA P F₁ F₂ x * rC P F₁ F₂ x := by rw [hS, rN]
  have hN : rN P F₁ F₂ x = rB P F₁ F₂ x ^ 2 - rA P F₁ F₂ x * rC P F₁ F₂ x := rfl
  rw [D2_ruleFieldK]
  linear_combination (-(rA P F₁ F₂ x * g x ^ 2)) * hσ + (-rA P F₁ F₂ x) * hS' +
    (2 * rA P F₁ F₂ x) * hN

end Fields

/-! ### L6 -/

lemma rN_frame (P : MvPolynomial (Fin 3) 𝕜) (p₁ q₁ p₂ q₂ : 𝕜) (x : Fin 3 → 𝕜) :
    rN P (frame P p₁ q₁) (frame P p₂ q₂) x = (p₁ * q₂ - q₁ * p₂) ^ 2 * eval x (disc2 P) := by
  rw [rN, rA, rB, rC, eval_hess2_frame, eval_hess2_frame, eval_hess2_frame, eval_disc2]
  ring

lemma ruleField_detK (P : MvPolynomial (Fin 3) 𝕜) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) 𝕜)
    (g : (Fin 3 → 𝕜) → 𝕜) (x : Fin 3 → 𝕜) :
    ruleFieldK P F₁ F₂ g 1 x 1 * ruleFieldK P F₁ F₂ g (-1) x 2 -
        ruleFieldK P F₁ F₂ g 1 x 2 * ruleFieldK P F₁ F₂ g (-1) x 1 =
      2 * g x * rA P F₁ F₂ x *
        (vecEval x F₁ 1 * vecEval x F₂ 2 - vecEval x F₁ 2 * vecEval x F₂ 1) := by
  simp only [ruleFieldK, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma frame_det (P : MvPolynomial (Fin 3) 𝕜) (p₁ q₁ p₂ q₂ : 𝕜) (x : Fin 3 → 𝕜) :
    vecEval x (frame P p₁ q₁) 1 * vecEval x (frame P p₂ q₂) 2 -
        vecEval x (frame P p₁ q₁) 2 * vecEval x (frame P p₂ q₂) 1 =
      eval x (pderiv 0 P) ^ 2 * (p₁ * q₂ - q₁ * p₂) := by
  rw [frame_one, frame_one, frame_two, frame_two]
  ring

end Algebra

section Analysis

variable [RCLike 𝕜]

lemma contDiff_rN (P : MvPolynomial (Fin 3) 𝕜) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) 𝕜)
    {n : WithTop ℕ∞} : ContDiff 𝕜 n (fun x => rN P F₁ F₂ x) := by
  show ContDiff 𝕜 n (fun x => eval x (hess2 P F₁ F₂) ^ 2 -
    eval x (hess2 P F₁ F₁) * eval x (hess2 P F₂ F₂))
  exact ((contDiff_eval _).pow 2).sub ((contDiff_eval _).mul (contDiff_eval _))

lemma contDiffAt_ruleFieldK (P : MvPolynomial (Fin 3) 𝕜) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) 𝕜)
    (σ : 𝕜) {g : (Fin 3 → 𝕜) → 𝕜} {x : Fin 3 → 𝕜} (hg : ContDiffAt 𝕜 1 g x) :
    ContDiffAt 𝕜 1 (ruleFieldK P F₁ F₂ g σ) x := by
  have ha : ContDiffAt 𝕜 1 (fun y => rA P F₁ F₂ y) x := (contDiff_eval _).contDiffAt
  have hb : ContDiffAt 𝕜 1 (fun y => rB P F₁ F₂ y) x := (contDiff_eval _).contDiffAt
  have h1 : ContDiffAt 𝕜 1 (fun y => vecEval y F₁) x := (contDiff_vecEval F₁).contDiffAt
  have h2 : ContDiffAt 𝕜 1 (fun y => vecEval y F₂) x := (contDiff_vecEval F₂).contDiffAt
  unfold ruleFieldK
  exact ((hb.neg.add (contDiffAt_const.mul hg)).smul h1).add (ha.smul h2)

/-- The derivative of an asymptotic field along itself is parallel to it on `Z P`. -/
lemma ruleField_parallelK {P : MvPolynomial (Fin 3) 𝕜} {F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) 𝕜}
    {g : (Fin 3 → 𝕜) → 𝕜} {U : Set (Fin 3 → 𝕜)} (hU : IsOpen U)
    (hUg : ∀ x ∈ U, ContDiffAt 𝕜 1 g x) (hUs : ∀ x ∈ U, g x ^ 2 = rN P F₁ F₂ x)
    (hUn : ∀ x ∈ U, rN P F₁ F₂ x ≠ 0)
    (hUa : ∀ x ∈ U, rA P F₁ F₂ x ≠ 0) (hUx : ∀ x ∈ U, eval x (pderiv 0 P) ≠ 0)
    (hUN : ∀ x ∈ U, eval x (disc2 P) ≠ 0) (htan₁ : ∀ x, D1 P x (vecEval x F₁) = 0)
    (htan₂ : ∀ x, D1 P x (vecEval x F₂) = 0) (hM : ∀ k, P ∣ divMinors P k) {σ : 𝕜}
    (hσ : σ ^ 2 = 1) (hne : ∀ x ∈ U, ruleFieldK P F₁ F₂ g σ x ≠ 0) {z : Fin 3 → 𝕜}
    (hz : z ∈ zeroSet P ∩ U) :
    ∃ c : 𝕜, fderiv 𝕜 (ruleFieldK P F₁ F₂ g σ) z (ruleFieldK P F₁ F₂ g σ z) =
      c • ruleFieldK P F₁ F₂ g σ z := by
  set V := ruleFieldK P F₁ F₂ g σ with hVdef
  have hVd : HasFDerivAt V (fderiv 𝕜 V z) z :=
    ((contDiffAt_ruleFieldK P F₁ F₂ σ (hUg z hz.2)).differentiableAt one_ne_zero).hasFDerivAt
  have hU1 : ∀ x ∈ U, D1 P x (V x) = 0 := fun x _ =>
    D1_ruleFieldK P F₁ F₂ g σ x (htan₁ x) (htan₂ x)
  have hU2 : ∀ x ∈ U, D2 P x (V x) (V x) = 0 := fun x hx =>
    D2_ruleField_selfK P F₁ F₂ hσ (hUs x hx)
  obtain ⟨F', hF', hF'app⟩ := hasFDerivAt_D1_field P hVd
  have hF0 : F' = 0 := clm_eq_zero_of_eventually_zero hF'
    (eventually_of_mem (hU.mem_nhds hz.2) fun x hx => hU1 x hx)
  obtain ⟨G', hG', hG'app⟩ := hasFDerivAt_D2_field P hVd
  have hG0 : G' = 0 := clm_eq_zero_of_eventually_zero hG'
    (eventually_of_mem (hU.mem_nhds hz.2) fun x hx => hU2 x hx)
  set w := fderiv 𝕜 V z (V z) with hw
  have e1 := hF'app (V z)
  rw [hF0, ContinuousLinearMap.zero_apply, hU2 z hz.2, add_zero] at e1
  have e2 := hG'app (V z)
  rw [hG0, ContinuousLinearMap.zero_apply] at e2
  have hminors : ∀ k, eval z (divMinors P k) = 0 := fun k => by
    obtain ⟨R, hR⟩ := hM k
    rw [hR, map_mul, show eval z P = 0 from hz.1, zero_mul]
  have h3 : D3 P z (V z) (V z) (V z) = 0 :=
    D3_eq_zero_of_asymptoticK (hUx z hz.2) (hUN z hz.2) hminors (hU1 z hz.2) (hU2 z hz.2)
  rw [h3, add_zero, D2_comm P z w (V z)] at e2
  have hvw : D2 P z (V z) w = 0 := by
    have h2 : (2 : 𝕜) * D2 P z (V z) w = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hcross : D2 P z (V z) (ruleFieldK P F₁ F₂ g (-σ) z) ≠ 0 := by
    rw [hVdef, D2_ruleField_crossK P F₁ F₂ hσ (hUs z hz.2)]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) (hUa z hz.2)) (hUn z hz.2)
  exact parallel_of_D2 (hUx z hz.2) (hU1 z hz.2)
    (D1_ruleFieldK P F₁ F₂ g (-σ) z (htan₁ z) (htan₂ z)) e1.symm (hne z hz.2) (hU2 z hz.2)
    hcross hvw

/-- The conclusion of L6 at `z₀`: two independent `C¹` line fields near `z₀` whose lines through
points of `Z P` lie in `Z P`. -/
def DoubleRuledAt (P : MvPolynomial (Fin 3) 𝕜) (z₀ : Fin 3 → 𝕜) : Prop :=
  ∃ U ∈ 𝓝 z₀, ∃ V₁ V₂ : (Fin 3 → 𝕜) → (Fin 3 → 𝕜), ContDiffOn 𝕜 1 V₁ U ∧ ContDiffOn 𝕜 1 V₂ U ∧
    (∀ z ∈ U, LinearIndependent 𝕜 ![V₁ z, V₂ z]) ∧
    ∀ z ∈ zeroSet P ∩ U, line z (V₁ z) ⊆ zeroSet P ∧ line z (V₂ z) ⊆ zeroSet P

/-- A `C¹` square root near the square of a nonzero `w₀` (inverse function theorem). -/
lemma exists_local_sqrt {w₀ : 𝕜} (hw₀ : w₀ ≠ 0) :
    ∃ g : 𝕜 → 𝕜, ∃ W : Set 𝕜, IsOpen W ∧ w₀ ^ 2 ∈ W ∧
      ∀ y ∈ W, ContDiffAt 𝕜 1 g y ∧ g y ^ 2 = y := by
  have h2 : (2 : 𝕜) * w₀ ≠ 0 := mul_ne_zero two_ne_zero hw₀
  have hd : HasStrictDerivAt (fun w : 𝕜 => w ^ 2) (2 * w₀) w₀ := by
    simpa using hasStrictDerivAt_pow 2 w₀
  have hf := hd.hasStrictFDerivAt_equiv h2
  have hcd : ContDiffAt 𝕜 1 (fun w : 𝕜 => w ^ 2) w₀ := (contDiff_id.pow 2).contDiffAt
  have hg : ContDiffAt 𝕜 1 (hf.localInverse _ _ _) (w₀ ^ 2) :=
    hcd.to_localInverse hf.hasFDerivAt one_ne_zero
  have hev := (hg.eventually (by simp)).and hf.eventually_right_inverse
  obtain ⟨W, hW, hWo, hW₀⟩ := eventually_nhds_iff.1 hev
  exact ⟨hf.localInverse _ _ _, W, hWo, hW₀, hW⟩

lemma local_double_ruling_frameK {P : MvPolynomial (Fin 3) 𝕜} {z₀ : Fin 3 → 𝕜}
    (hM : ∀ k, P ∣ divMinors P k) (hx : eval z₀ (pderiv 0 P) ≠ 0)
    (hN : eval z₀ (disc2 P) ≠ 0) (hsq : IsSquare (eval z₀ (disc2 P))) {p₁ q₁ p₂ q₂ : 𝕜}
    (hdet : p₁ * q₂ - q₁ * p₂ ≠ 0)
    (ha₀ : rA P (frame P p₁ q₁) (frame P p₂ q₂) z₀ ≠ 0) : DoubleRuledAt P z₀ := by
  obtain ⟨F₁, hF₁⟩ : ∃ F, F = frame P p₁ q₁ := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, F = frame P p₂ q₂ := ⟨_, rfl⟩
  rw [← hF₁, ← hF₂] at ha₀
  have hrN : ∀ x, rN P F₁ F₂ x = (p₁ * q₂ - q₁ * p₂) ^ 2 * eval x (disc2 P) := fun x => by
    rw [hF₁, hF₂, rN_frame]
  obtain ⟨s₀, hs₀⟩ := hsq
  have hs₀0 : s₀ ≠ 0 := by
    rintro rfl
    exact hN (by rw [hs₀, mul_zero])
  obtain ⟨g, W, hWo, hW₀, hgW⟩ := exists_local_sqrt (mul_ne_zero hdet hs₀0)
  have hrN₀ : rN P F₁ F₂ z₀ = ((p₁ * q₂ - q₁ * p₂) * s₀) ^ 2 := by
    rw [hrN, hs₀]
    ring
  have hrNc : Continuous fun x => rN P F₁ F₂ x := (contDiff_rN P F₁ F₂ (n := 0)).continuous
  obtain ⟨U, hUdef⟩ : ∃ U : Set (Fin 3 → 𝕜), U = {x | eval x (pderiv 0 P) ≠ 0 ∧
      eval x (disc2 P) ≠ 0 ∧ rA P F₁ F₂ x ≠ 0 ∧ rN P F₁ F₂ x ∈ W} := ⟨_, rfl⟩
  have hU : IsOpen U := by
    rw [hUdef]
    exact (isOpen_ne_fun (continuous_eval' _) continuous_const).inter
      ((isOpen_ne_fun (continuous_eval' _) continuous_const).inter
        ((isOpen_ne_fun (continuous_eval' _) continuous_const).inter (hWo.preimage hrNc)))
  have hmem : ∀ x ∈ U, eval x (pderiv 0 P) ≠ 0 ∧ eval x (disc2 P) ≠ 0 ∧ rA P F₁ F₂ x ≠ 0 ∧
      rN P F₁ F₂ x ∈ W := fun x hx' => by rw [hUdef] at hx'; exact hx'
  have hz₀U : z₀ ∈ U := by
    rw [hUdef]
    exact ⟨hx, hN, ha₀, by rw [hrN₀]; exact hW₀⟩
  obtain ⟨G, hGdef⟩ : ∃ G : (Fin 3 → 𝕜) → 𝕜, G = fun x => g (rN P F₁ F₂ x) := ⟨_, rfl⟩
  have hGs : ∀ x ∈ U, G x ^ 2 = rN P F₁ F₂ x := fun x hx' => by
    rw [hGdef]
    exact (hgW _ (hmem x hx').2.2.2).2
  have hn : ∀ x ∈ U, rN P F₁ F₂ x ≠ 0 := fun x hx' => by
    rw [hrN]
    exact mul_ne_zero (pow_ne_zero 2 hdet) (hmem x hx').2.1
  have hG0 : ∀ x ∈ U, G x ≠ 0 := fun x hx' h0 =>
    hn x hx' (by rw [← hGs x hx', h0]; ring)
  have hGc : ∀ x ∈ U, ContDiffAt 𝕜 1 G x := fun x hx' => by
    rw [hGdef]
    exact (hgW _ (hmem x hx').2.2.2).1.comp x (contDiff_rN P F₁ F₂).contDiffAt
  have hdetx : ∀ x ∈ U, ruleFieldK P F₁ F₂ G 1 x 1 * ruleFieldK P F₁ F₂ G (-1) x 2 -
      ruleFieldK P F₁ F₂ G 1 x 2 * ruleFieldK P F₁ F₂ G (-1) x 1 ≠ 0 := fun x hx' => by
    rw [ruleField_detK, hF₁, hF₂, frame_det, ← hF₁, ← hF₂]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (hG0 x hx')) (hmem x hx').2.2.1)
      (mul_ne_zero (pow_ne_zero 2 (hmem x hx').1) hdet)
  have hne₁ : ∀ x ∈ U, ruleFieldK P F₁ F₂ G 1 x ≠ 0 := fun x hx' =>
    ne_zero_of_det (hdetx x hx')
  have hne₂ : ∀ x ∈ U, ruleFieldK P F₁ F₂ G (-1) x ≠ 0 := fun x hx' => by
    intro h0
    apply hdetx x hx'
    rw [h0]
    simp
  have hcd : ∀ σ : 𝕜, ContDiffOn 𝕜 1 (ruleFieldK P F₁ F₂ G σ) U := fun σ x hx' =>
    (contDiffAt_ruleFieldK P F₁ F₂ σ (hGc x hx')).contDiffWithinAt
  have htan₁ : ∀ x, D1 P x (vecEval x F₁) = 0 := fun x => by rw [hF₁]; exact D1_frame P p₁ q₁ x
  have htan₂ : ∀ x, D1 P x (vecEval x F₂) = 0 := fun x => by rw [hF₂]; exact D1_frame P p₂ q₂ x
  have hlines : ∀ σ : 𝕜, σ ^ 2 = 1 → (∀ x ∈ U, ruleFieldK P F₁ F₂ G σ x ≠ 0) →
      ∀ z ∈ zeroSet P ∩ U, line z (ruleFieldK P F₁ F₂ G σ z) ⊆ zeroSet P :=
    fun σ hσ hneσ z hz => line_subset_of_parallel_field hU (hcd σ)
      (fun x _ => D1_ruleFieldK P F₁ F₂ G σ x (htan₁ x) (htan₂ x)) hneσ
      (fun x hx' => ruleField_parallelK hU hGc hGs hn (fun y hy => (hmem y hy).2.2.1)
        (fun y hy => (hmem y hy).1) (fun y hy => (hmem y hy).2.1) htan₁ htan₂ hM hσ hneσ hx') hz
  exact ⟨U, hU.mem_nhds hz₀U, ruleFieldK P F₁ F₂ G 1, ruleFieldK P F₁ F₂ G (-1), hcd 1,
    hcd (-1), fun x hx' => pair_indep_of_det (hdetx x hx'),
    fun z hz => ⟨hlines 1 (by norm_num) hne₁ z hz, hlines (-1) (by norm_num) hne₂ z hz⟩⟩

/-- **L6 (local double ruling), over `RCLike 𝕜`.** At a point of `Z P` with `∂₀P ≠ 0`, `N ≠ 0`
and `N` a square, where `P ∣ divMinors P k` for all `k`, `Z P` is doubly ruled near `z₀`. -/
theorem local_double_rulingK {P : MvPolynomial (Fin 3) 𝕜} {z₀ : Fin 3 → 𝕜}
    (hM : ∀ k, P ∣ divMinors P k) (_hz₀ : z₀ ∈ zeroSet P)
    (hx : eval z₀ (pderiv 0 P) ≠ 0) (hN : eval z₀ (disc2 P) ≠ 0)
    (hsq : IsSquare (eval z₀ (disc2 P))) : DoubleRuledAt P z₀ := by
  have hA : ∀ p₁ q₁ p₂ q₂ : 𝕜, rA P (frame P p₁ q₁) (frame P p₂ q₂) z₀ =
      p₁ * p₁ * eval z₀ (f2coef P 0) + (p₁ * q₁ + q₁ * p₁) * eval z₀ (f2coef P 1) +
        q₁ * q₁ * eval z₀ (f2coef P 2) := fun p₁ q₁ p₂ q₂ => eval_hess2_frame P p₁ q₁ p₁ q₁ z₀
  have hN' := hN
  rw [eval_disc2] at hN'
  by_cases hA0 : eval z₀ (f2coef P 0) = 0
  · by_cases hC0 : eval z₀ (f2coef P 2) = 0
    · refine local_double_ruling_frameK hM hx hN hsq
        (p₁ := 1) (q₁ := 1) (p₂ := 0) (q₂ := 1) (by norm_num) ?_
      rw [hA, hA0, hC0]
      rw [hA0, hC0] at hN'
      intro h
      apply hN'
      have hB : (2 : 𝕜) * eval z₀ (f2coef P 1) = 0 := by linear_combination h
      rw [(mul_eq_zero.1 hB).resolve_left two_ne_zero]
      ring
    · refine local_double_ruling_frameK hM hx hN hsq
        (p₁ := 0) (q₁ := 1) (p₂ := 1) (q₂ := 0) (by norm_num) ?_
      rw [hA]
      simpa using hC0
  · refine local_double_ruling_frameK hM hx hN hsq
      (p₁ := 1) (q₁ := 0) (p₂ := 0) (q₂ := 1) (by norm_num) ?_
    rw [hA]
    simpa using hA0

end Analysis

/-! ### Real statements -/

section Real

variable (P : MvPolynomial (Fin 3) ℝ) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) ℝ)

/-- The asymptotic field `(-b + σ √n) E₁ + a E₂` (`σ = ±1`). -/
noncomputable def ruleField (P : MvPolynomial (Fin 3) ℝ) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (σ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ruleFieldK P F₁ F₂ (fun y => √(rN P F₁ F₂ y)) σ x

lemma contDiffAt_sqrt_rN {x : Fin 3 → ℝ} (hn : 0 < rN P F₁ F₂ x) :
    ContDiffAt ℝ 1 (fun y => √(rN P F₁ F₂ y)) x :=
  (contDiff_rN P F₁ F₂).contDiffAt.sqrt hn.ne'

lemma contDiffAt_ruleField (σ : ℝ) {x : Fin 3 → ℝ} (hn : 0 < rN P F₁ F₂ x) :
    ContDiffAt ℝ 1 (ruleField P F₁ F₂ σ) x :=
  contDiffAt_ruleFieldK P F₁ F₂ σ (contDiffAt_sqrt_rN P F₁ F₂ hn)

lemma D1_ruleField (σ : ℝ) (x : Fin 3 → ℝ) (h₁ : D1 P x (vecEval x F₁) = 0)
    (h₂ : D1 P x (vecEval x F₂) = 0) : D1 P x (ruleField P F₁ F₂ σ x) = 0 :=
  D1_ruleFieldK P F₁ F₂ _ σ x h₁ h₂

lemma D2_ruleField (σ τ : ℝ) (x : Fin 3 → ℝ) :
    D2 P x (ruleField P F₁ F₂ σ x) (ruleField P F₁ F₂ τ x) =
      (-rB P F₁ F₂ x + σ * √(rN P F₁ F₂ x)) * (-rB P F₁ F₂ x + τ * √(rN P F₁ F₂ x)) *
          rA P F₁ F₂ x +
        ((-rB P F₁ F₂ x + σ * √(rN P F₁ F₂ x)) * rA P F₁ F₂ x +
          rA P F₁ F₂ x * (-rB P F₁ F₂ x + τ * √(rN P F₁ F₂ x))) * rB P F₁ F₂ x +
        rA P F₁ F₂ x * rA P F₁ F₂ x * rC P F₁ F₂ x :=
  D2_ruleFieldK P F₁ F₂ _ σ τ x

lemma D2_ruleField_self {σ : ℝ} (hσ : σ ^ 2 = 1) {x : Fin 3 → ℝ} (hn : 0 ≤ rN P F₁ F₂ x) :
    D2 P x (ruleField P F₁ F₂ σ x) (ruleField P F₁ F₂ σ x) = 0 :=
  D2_ruleField_selfK P F₁ F₂ hσ (Real.sq_sqrt hn)

lemma D2_ruleField_cross {σ : ℝ} (hσ : σ ^ 2 = 1) {x : Fin 3 → ℝ} (hn : 0 ≤ rN P F₁ F₂ x) :
    D2 P x (ruleField P F₁ F₂ σ x) (ruleField P F₁ F₂ (-σ) x) =
      -2 * rA P F₁ F₂ x * rN P F₁ F₂ x :=
  D2_ruleField_crossK P F₁ F₂ hσ (Real.sq_sqrt hn)

end Real

/-- The derivative of an asymptotic field along itself is parallel to it on `Z P`. -/
lemma ruleField_parallel {P : MvPolynomial (Fin 3) ℝ} {F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hUn : ∀ x ∈ U, 0 < rN P F₁ F₂ x)
    (hUa : ∀ x ∈ U, rA P F₁ F₂ x ≠ 0) (hUx : ∀ x ∈ U, eval x (pderiv 0 P) ≠ 0)
    (hUN : ∀ x ∈ U, 0 < eval x (disc2 P)) (htan₁ : ∀ x, D1 P x (vecEval x F₁) = 0)
    (htan₂ : ∀ x, D1 P x (vecEval x F₂) = 0) (hM : ∀ k, P ∣ divMinors P k) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (hne : ∀ x ∈ U, ruleField P F₁ F₂ σ x ≠ 0) {z : Fin 3 → ℝ}
    (hz : z ∈ zeroSet P ∩ U) :
    ∃ c : ℝ, fderiv ℝ (ruleField P F₁ F₂ σ) z (ruleField P F₁ F₂ σ z) =
      c • ruleField P F₁ F₂ σ z :=
  ruleField_parallelK hU (fun x hx => contDiffAt_sqrt_rN P F₁ F₂ (hUn x hx))
    (fun x hx => Real.sq_sqrt (hUn x hx).le) (fun x hx => (hUn x hx).ne') hUa hUx
    (fun x hx => (hUN x hx).ne') htan₁ htan₂ hM hσ hne hz

lemma ruleField_det (P : MvPolynomial (Fin 3) ℝ) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    ruleField P F₁ F₂ 1 x 1 * ruleField P F₁ F₂ (-1) x 2 -
        ruleField P F₁ F₂ 1 x 2 * ruleField P F₁ F₂ (-1) x 1 =
      2 * √(rN P F₁ F₂ x) * rA P F₁ F₂ x *
        (vecEval x F₁ 1 * vecEval x F₂ 2 - vecEval x F₁ 2 * vecEval x F₂ 1) :=
  ruleField_detK P F₁ F₂ _ x

/-- The open set `{∂₀P ≠ 0, N > 0, a ≠ 0}`. -/
def ruleSet (P : MvPolynomial (Fin 3) ℝ) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    Set (Fin 3 → ℝ) :=
  {x | eval x (pderiv 0 P) ≠ 0 ∧ 0 < eval x (disc2 P) ∧ rA P F₁ F₂ x ≠ 0}

lemma isOpen_ruleSet (P : MvPolynomial (Fin 3) ℝ) (F₁ F₂ : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    IsOpen (ruleSet P F₁ F₂) :=
  (isOpen_ne_fun (continuous_eval' _) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_eval' _)).inter
      (isOpen_ne_fun (continuous_eval' _) continuous_const))

lemma local_double_ruling_frame {P : MvPolynomial (Fin 3) ℝ} {z₀ : Fin 3 → ℝ}
    (hM : ∀ k, P ∣ divMinors P k) (hx : eval z₀ (pderiv 0 P) ≠ 0)
    (hN : 0 < eval z₀ (disc2 P)) {p₁ q₁ p₂ q₂ : ℝ} (hdet : p₁ * q₂ - q₁ * p₂ ≠ 0)
    (ha₀ : rA P (frame P p₁ q₁) (frame P p₂ q₂) z₀ ≠ 0) : DoubleRuledAt P z₀ :=
  local_double_ruling_frameK hM hx hN.ne' ⟨_, (Real.mul_self_sqrt hN.le).symm⟩ hdet ha₀

/-- **L6 (local double ruling).** At a point of `Z P` with `∂₀P ≠ 0` and `N > 0`, where
`P ∣ divMinors P k` for all `k`, `Z P` is doubly ruled near `z₀` by lines along two independent
`C¹` fields. -/
theorem local_double_ruling {P : MvPolynomial (Fin 3) ℝ} {z₀ : Fin 3 → ℝ}
    (hM : ∀ k, P ∣ divMinors P k) (hz₀ : z₀ ∈ zeroSet P)
    (hx : eval z₀ (pderiv 0 P) ≠ 0) (hN : 0 < eval z₀ (disc2 P)) :
    ∃ U ∈ 𝓝 z₀, ∃ V₁ V₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiffOn ℝ 1 V₁ U ∧
      ContDiffOn ℝ 1 V₂ U ∧ (∀ z ∈ U, LinearIndependent ℝ ![V₁ z, V₂ z]) ∧
      ∀ z ∈ zeroSet P ∩ U, line z (V₁ z) ⊆ zeroSet P ∧ line z (V₂ z) ⊆ zeroSet P :=
  local_double_rulingK hM hz₀ hx hN.ne' ⟨_, (Real.mul_self_sqrt hN.le).symm⟩

end Erdos655.CPS
