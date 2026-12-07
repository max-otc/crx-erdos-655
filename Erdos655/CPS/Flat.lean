module

public import Erdos655.CPS.Grid3

@[expose] public section

/-!
# CPS L9: flat surfaces are planes

`P ∣ A, B, C` (the Hessian vanishes on the tangent plane along `Z P`). Route through the lines of
L6/L7 instead of a `C¹` graph:
* `A = 0` on `Z P`: the polynomial field `e₁ = tan1 P` has `De₁[e₁]` tangent with zero last
  coordinate, hence parallel to `e₁`; `line_subset_of_parallel_field` puts the `e₁`-line through
  every smooth point of `Z P` into `Z P`. Likewise `e₂ = tan2 P` with `C = 0`.
* `B = 0` on `Z P`: along the `e₂`-line through `z₀`, `(∂₁P/∂₀P)' = B/(∂₀P)² · (const) = 0`, so the
  `e₁`-direction is constant along it.
* The `e₂`-line through every `p ∈ Z P` near `z₀` meets the `e₁`-lines through `z₀` and through a
  second point of the `e₂`-line of `z₀` (`grid_meet`), both inside the tangent plane `Π₀` at
  `z₀`, at distinct parameters. So `Z P` near `z₀` lies in `Π₀` and L4 gives `deg P ≤ 1`.
-/

open MvPolynomial Set Filter Topology Metric

namespace Erdos655.CPS

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A tangent polynomial field `E` with a coordinate `j` that vanishes identically, at a point
where `D²P(E, E) = 0`, has `DE[E] ∥ E` (given that vectors with zero `j`-th coordinate are
parallel to `E` in the last two coordinates). -/
lemma polyField_parallel {P : MvPolynomial (Fin 3) 𝕜} {E : Fin 3 → MvPolynomial (Fin 3) 𝕜}
    (htan : ∀ x, D1 P x (vecEval x E) = 0) {j : Fin 3} (hj : E j = 0)
    {z : Fin 3 → 𝕜} (hx : eval z (pderiv 0 P) ≠ 0) (hE0 : vecEval z E ≠ 0)
    (hdet0 : ∀ w : Fin 3 → 𝕜, w j = 0 → vecEval z E 1 * w 2 - vecEval z E 2 * w 1 = 0)
    (hasym : D2 P z (vecEval z E) (vecEval z E) = 0) :
    ∃ c : 𝕜, fderiv 𝕜 (fun x => vecEval x E) z (vecEval z E) = c • vecEval z E := by
  have hVd : HasFDerivAt (fun x => vecEval x E) (fderiv 𝕜 (fun x => vecEval x E) z) z :=
    ((contDiff_vecEval E (n := 1)).differentiable one_ne_zero z).hasFDerivAt
  set V' := fderiv 𝕜 (fun x => vecEval x E) z with hV'
  obtain ⟨F', hF', hF'app⟩ := hasFDerivAt_D1_field P hVd
  have hF0 : F' = 0 := clm_eq_zero_of_eventually_zero hF'
    (Filter.Eventually.of_forall fun x => htan x)
  have e1 := hF'app (vecEval z E)
  rw [hF0, ContinuousLinearMap.zero_apply, hasym, add_zero] at e1
  have hcomp := hasFDerivAt_pi'.1 hVd j
  have hj' : (ContinuousLinearMap.proj j).comp V' = 0 := clm_eq_zero_of_eventually_zero hcomp
    (Filter.Eventually.of_forall fun x => by simp [hj])
  have hwj : V' (vecEval z E) j = 0 := by
    have := congrArg (fun L : (Fin 3 → 𝕜) →L[𝕜] 𝕜 => L (vecEval z E)) hj'
    simpa using this
  exact tangent_parallel hx (htan z) e1.symm hE0 (hdet0 _ hwj)

/-- Derivative of a polynomial along a line. -/
lemma hasDerivAt_eval_line (Q : MvPolynomial (Fin 3) 𝕜) (a v : Fin 3 → 𝕜) (t : 𝕜) :
    HasDerivAt (fun s => eval (a + s • v) Q) (D1 Q (a + t • v) v) t := by
  have h := Polynomial.hasDerivAt (restrictLine Q a v) t
  rw [eval_derivative_restrictLine, ← D1_eq] at h
  simpa only [eval_restrictLine] using h

/-- The real-parameter line `s ↦ a + s v` (`s : ℝ`) in `𝕜³`. -/
lemma hasDerivAt_line_real (a v : Fin 3 → 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a + (s : 𝕜) • v) v t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : 𝕜)) 1 t := by
    simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t)
  simpa using (h1.smul_const v).const_add a

/-- Real-parameter derivative of a polynomial along a line. -/
lemma hasDerivAt_eval_line_real (Q : MvPolynomial (Fin 3) 𝕜) (a v : Fin 3 → 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ => eval (a + (s : 𝕜) • v) Q) (D1 Q (a + (t : 𝕜) • v) v) t := by
  have h := ((hasFDerivAt_eval Q (a + (t : 𝕜) • v)).restrictScalars ℝ).comp_hasDerivAt t
    (hasDerivAt_line_real a v t)
  rw [ContinuousLinearMap.coe_restrictScalars', gradL_apply] at h
  exact h

lemma eval_f2coef_one_alt (P : MvPolynomial (Fin 3) 𝕜) (x : Fin 3 → 𝕜) :
    eval x (f2coef P 1) = eval x (pderiv 0 P) * D1 (pderiv 1 P) x (vecEval x (tan2 P)) -
      eval x (pderiv 1 P) * D1 (pderiv 0 P) x (vecEval x (tan2 P)) := by
  rw [eval_f2coef_one, D2_eq, Fin.sum_univ_three]
  simp only [vecEval_apply, tan1_zero, tan1_one, tan1_two, map_neg, map_zero]
  ring

/-- **L9.** An irreducible `P` with `P ∣ A, B, C` and a smooth point `z₀ ∈ Z P` has degree
`≤ 1`. -/
theorem totalDegree_le_one_of_flat {P : MvPolynomial (Fin 3) 𝕜} (hP : Irreducible P)
    (hA : ∀ i, P ∣ f2coef P i) {z₀ : Fin 3 → 𝕜} (hz₀ : z₀ ∈ zeroSet P)
    (hx : eval z₀ (pderiv 0 P) ≠ 0) : P.totalDegree ≤ 1 := by
  have hzero : ∀ i, ∀ x ∈ zeroSet P, eval x (f2coef P i) = 0 := fun i x hx' => by
    obtain ⟨R, hR⟩ := hA i
    rw [hR, map_mul, show eval x P = 0 from hx', zero_mul]
  set W : Set (Fin 3 → 𝕜) := {x | eval x (pderiv 0 P) ≠ 0} with hWdef
  have hW : IsOpen W := isOpen_ne_fun (continuous_eval' _) continuous_const
  have hzW : z₀ ∈ W := hx
  -- `e₁`- and `e₂`-lines through smooth points of `Z P`
  have lines1 : ∀ z ∈ zeroSet P ∩ W, line z (vecEval z (tan1 P)) ⊆ zeroSet P := fun z hz =>
    line_subset_of_parallel_field (V := fun x => vecEval x (tan1 P)) hW
      (contDiff_vecEval _).contDiffOn (fun x _ => D1_tan1 P x)
      (fun x hx' h0 => (show eval x (pderiv 0 P) ≠ 0 from hx') (by simpa using congrFun h0 1))
      (fun x hx' => polyField_parallel (D1_tan1 P) (j := 2) rfl hx'.2
        (fun h0 => (show eval x (pderiv 0 P) ≠ 0 from hx'.2) (by simpa using congrFun h0 1))
        (fun w hw => by rw [hw]; simp)
        (by rw [← eval_f2coef_zero]; exact hzero 0 x hx'.1)) hz
  have lines2 : ∀ z ∈ zeroSet P ∩ W, line z (vecEval z (tan2 P)) ⊆ zeroSet P := fun z hz =>
    line_subset_of_parallel_field (V := fun x => vecEval x (tan2 P)) hW
      (contDiff_vecEval _).contDiffOn (fun x _ => D1_tan2 P x)
      (fun x hx' h0 => (show eval x (pderiv 0 P) ≠ 0 from hx') (by simpa using congrFun h0 2))
      (fun x hx' => polyField_parallel (D1_tan2 P) (j := 1) rfl hx'.2
        (fun h0 => (show eval x (pderiv 0 P) ≠ 0 from hx'.2) (by simpa using congrFun h0 2))
        (fun w hw => by rw [hw]; simp)
        (by rw [← eval_f2coef_two]; exact hzero 2 x hx'.1)) hz
  obtain ⟨ρ, hρ, hinj⟩ := graph_inj hx
  -- the `e₂`-line of `z₀`
  set e₂ := vecEval z₀ (tan2 P) with he₂
  have he₂1 : e₂ 1 = 0 := by simp [he₂]
  have hline₂ : line z₀ e₂ ⊆ zeroSet P := lines2 z₀ ⟨hz₀, hzW⟩
  have hcl : ContinuousAt (fun t : ℝ => z₀ + (t : 𝕜) • e₂) 0 :=
    (hasDerivAt_line_real z₀ e₂ 0).continuousAt
  have hev : ∀ᶠ t : ℝ in 𝓝 0, z₀ + (t : 𝕜) • e₂ ∈ W ∧ z₀ + (t : 𝕜) • e₂ ∈ ball z₀ ρ := by
    have h0 : z₀ + ((0 : ℝ) : 𝕜) • e₂ = z₀ := by simp
    have hA1 : ∀ᶠ t : ℝ in 𝓝 0, z₀ + (t : 𝕜) • e₂ ∈ W :=
      hcl.preimage_mem_nhds (show W ∈ 𝓝 (z₀ + ((0 : ℝ) : 𝕜) • e₂) by
        rw [h0]; exact hW.mem_nhds hzW)
    have hA2 : ∀ᶠ t : ℝ in 𝓝 0, z₀ + (t : 𝕜) • e₂ ∈ ball z₀ ρ :=
      hcl.preimage_mem_nhds (show ball z₀ ρ ∈ 𝓝 (z₀ + ((0 : ℝ) : 𝕜) • e₂) by
        rw [h0]; exact ball_mem_nhds z₀ hρ)
    exact hA1.and hA2
  obtain ⟨T, hT, hTball⟩ := Metric.eventually_nhds_iff.1 hev
  have hIcc : ∀ t ∈ Icc (0 : ℝ) (T / 2), z₀ + (t : 𝕜) • e₂ ∈ W ∧
      z₀ + (t : 𝕜) • e₂ ∈ ball z₀ ρ := by
    intro t ht
    refine hTball ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  -- `∂₁P/∂₀P` is constant along the `e₂`-line of `z₀`
  have hratio : ∀ t ∈ Icc (0 : ℝ) (T / 2),
      eval (z₀ + (t : 𝕜) • e₂) (pderiv 1 P) / eval (z₀ + (t : 𝕜) • e₂) (pderiv 0 P) =
        eval z₀ (pderiv 1 P) / eval z₀ (pderiv 0 P) := by
    have hderiv : ∀ t ∈ Icc (0 : ℝ) (T / 2), HasDerivAt
        (fun s : ℝ => eval (z₀ + (s : 𝕜) • e₂) (pderiv 1 P) / eval (z₀ + (s : 𝕜) • e₂) (pderiv 0 P)) 0 t := by
      intro t ht
      have hxW : eval (z₀ + (t : 𝕜) • e₂) (pderiv 0 P) ≠ 0 := (hIcc t ht).1
      have h := (hasDerivAt_eval_line_real (pderiv 1 P) z₀ e₂ t).div
        (hasDerivAt_eval_line_real (pderiv 0 P) z₀ e₂ t) hxW
      convert h using 1
      have hxZ : z₀ + (t : 𝕜) • e₂ ∈ zeroSet P := hline₂ ⟨(t : 𝕜), rfl⟩
      have htan : D1 P (z₀ + (t : 𝕜) • e₂) e₂ = 0 :=
        D1_eq_zero_of_line hline₂ ⟨(t : 𝕜), rfl⟩
      have hdec := tangent_decomp htan
      rw [he₂1, zero_smul, zero_add] at hdec
      have hB := eval_f2coef_one_alt P (z₀ + (t : 𝕜) • e₂)
      rw [hzero 1 _ hxZ] at hB
      have key : eval (z₀ + (t : 𝕜) • e₂) (pderiv 0 P) *
          (D1 (pderiv 1 P) (z₀ + (t : 𝕜) • e₂) e₂ * eval (z₀ + (t : 𝕜) • e₂) (pderiv 0 P) -
            eval (z₀ + (t : 𝕜) • e₂) (pderiv 1 P) * D1 (pderiv 0 P) (z₀ + (t : 𝕜) • e₂) e₂) = 0 := by
        have h1 : eval (z₀ + (t : 𝕜) • e₂) (pderiv 0 P) * D1 (pderiv 1 P) (z₀ + (t : 𝕜) • e₂) e₂ =
            e₂ 2 * D1 (pderiv 1 P) (z₀ + (t : 𝕜) • e₂) (vecEval (z₀ + (t : 𝕜) • e₂) (tan2 P)) := by
          rw [← D1_smul (pderiv 1 P) (z₀ + (t : 𝕜) • e₂) e₂ (eval (z₀ + (t : 𝕜) • e₂) (pderiv 0 P)), hdec,
            D1_smul]
        have h0 : eval (z₀ + (t : 𝕜) • e₂) (pderiv 0 P) * D1 (pderiv 0 P) (z₀ + (t : 𝕜) • e₂) e₂ =
            e₂ 2 * D1 (pderiv 0 P) (z₀ + (t : 𝕜) • e₂) (vecEval (z₀ + (t : 𝕜) • e₂) (tan2 P)) := by
          rw [← D1_smul (pderiv 0 P) (z₀ + (t : 𝕜) • e₂) e₂ (eval (z₀ + (t : 𝕜) • e₂) (pderiv 0 P)), hdec,
            D1_smul]
        linear_combination eval (z₀ + (t : 𝕜) • e₂) (pderiv 0 P) * h1 -
          eval (z₀ + (t : 𝕜) • e₂) (pderiv 1 P) * h0 - e₂ 2 * hB
      have hnum := (mul_eq_zero.1 key).resolve_left hxW
      rw [hnum, zero_div]
    have hc : ContinuousOn
        (fun s : ℝ => eval (z₀ + (s : 𝕜) • e₂) (pderiv 1 P) / eval (z₀ + (s : 𝕜) • e₂) (pderiv 0 P))
        (Icc 0 (T / 2)) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hconst := constant_of_has_deriv_right_zero hc
      (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    intro t ht
    have := hconst t ht
    simpa using this
  -- the second base point `b'`
  set u : ℝ := T / 4 with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have huI : u ∈ Icc (0 : ℝ) (T / 2) := ⟨hu0.le, by rw [hu]; linarith⟩
  set b' := z₀ + (u : 𝕜) • e₂ with hb'
  have hb'W : b' ∈ W := (hIcc u huI).1
  have hb'ball : b' ∈ ball z₀ ρ := (hIcc u huI).2
  have hb'Z : b' ∈ zeroSet P := hline₂ ⟨(u : 𝕜), rfl⟩
  have hb'ratio : eval b' (pderiv 1 P) * eval z₀ (pderiv 0 P) =
      eval z₀ (pderiv 1 P) * eval b' (pderiv 0 P) := by
    have h := hratio u huI
    rw [← hb'] at h
    rw [div_eq_div_iff hb'W hx] at h
    linear_combination h
  -- the tangent plane at `z₀`
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → 𝕜, c = fun i => eval z₀ (pderiv i P) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := fun h0 => hx (by simpa [hc] using congrFun h0 0)
  have hplane : ∀ y : Fin 3 → 𝕜, eval y (planePoly c z₀) = D1 P z₀ (y - z₀) := fun y => by
    rw [eval_planePoly, D1_eq, hc]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  have hm₀ : line z₀ (vecEval z₀ (tan1 P)) ⊆ zeroSet (planePoly c z₀) := by
    rintro y ⟨s, rfl⟩
    show eval (z₀ + s • vecEval z₀ (tan1 P)) (planePoly c z₀) = 0
    rw [hplane, add_sub_cancel_left, D1_smul, D1_tan1, mul_zero]
  have hm₁ : line b' (vecEval b' (tan1 P)) ⊆ zeroSet (planePoly c z₀) := by
    rintro y ⟨s, rfl⟩
    show eval (b' + s • vecEval b' (tan1 P)) (planePoly c z₀) = 0
    have he : b' + s • vecEval b' (tan1 P) - z₀ = (u : 𝕜) • e₂ + s • vecEval b' (tan1 P) := by
      rw [hb']; abel
    rw [hplane, he, D1_add, D1_smul, D1_smul, he₂, D1_tan2, mul_zero, zero_add, D1_eq,
      Fin.sum_univ_three]
    simp only [vecEval_apply, tan1_zero, tan1_one, tan1_two, map_neg, map_zero]
    linear_combination (-s) * hb'ratio
  -- the `e₂`-line through `p` meets both `e₁`-lines
  have hVc : ContinuousAt (fun x => vecEval x (tan2 P)) z₀ :=
    (contDiff_vecEval (tan2 P) (n := 0)).continuous.continuousAt
  have hVline : ∀ᶠ p in 𝓝 z₀, p ∈ zeroSet P → line p (vecEval p (tan2 P)) ⊆ zeroSet P := by
    filter_upwards [hW.mem_nhds hzW] with p hp hpZ using lines2 p ⟨hpZ, hp⟩
  have hδ₀ : vecEval z₀ (tan2 P) 1 * vecEval z₀ (tan1 P) 2 -
      vecEval z₀ (tan2 P) 2 * vecEval z₀ (tan1 P) 1 ≠ 0 := by
    simp only [vecEval_apply, tan1_one, tan1_two, tan2_one, tan2_two, map_zero]
    rw [mul_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero hx hx
  have hδ₁ : vecEval z₀ (tan2 P) 1 * vecEval b' (tan1 P) 2 -
      vecEval z₀ (tan2 P) 2 * vecEval b' (tan1 P) 1 ≠ 0 := by
    simp only [vecEval_apply, tan1_one, tan1_two, tan2_one, tan2_two, map_zero]
    rw [mul_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero hx hb'W
  obtain ⟨r₀, hr₀c, hr₀0, hr₀⟩ := grid_meet hinj hVc hVline (lines1 z₀ ⟨hz₀, hzW⟩)
    (u := 0) (by simp) (mem_ball_self hρ) hδ₀
  obtain ⟨r₁, hr₁c, hr₁0, hr₁⟩ := grid_meet hinj hVc hVline (lines1 b' ⟨hb'Z, hb'W⟩)
    (u := (u : 𝕜)) rfl hb'ball hδ₁
  have hne : (fun p => r₀ p - r₁ p) z₀ ≠ 0 := by
    show r₀ z₀ - r₁ z₀ ≠ 0
    rw [hr₀0, hr₁0, zero_sub, neg_ne_zero]
    exact_mod_cast hu0.ne'
  have hdvd : P ∣ planePoly c z₀ := by
    refine dvd_of_eventually hP hz₀ hx ?_
    filter_upwards [hr₀, hr₁, (hr₀c.sub hr₁c).eventually_ne hne] with p h0 h1 hd hpZ
    exact affine_zero_of_two (sub_ne_zero.1 hd) (hm₀ (h0 hpZ)) (hm₁ (h1 hpZ))
  exact totalDegree_le_one_of_dvd_plane hc0 hdvd

end Erdos655.CPS
