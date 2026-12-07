module

public import Erdos655.CPS.Elim
public import Erdos655.CPS.Taylor

@[expose] public section

/-!
# CPS L4: vanishing on an open piece of `Z P` gives `P ∣ Q`

`P` irreducible over `RCLike 𝕜`, `z₀ ∈ Z P`, `∂₀P (z₀) ≠ 0`, and `Q = 0` on `Z P ∩ B(z₀, r)`. If
`P ∤ Q` then `P, Q` are relatively prime and `elim P Q ≠ 0` (Elim.lean). The chart
`F x = (P x, x₁, x₂)` has invertible strict derivative at `z₀` (`exists_chart`), so by the inverse
function theorem `F` maps `B(z₀, r)` onto a neighbourhood of `F z₀ = (0, z₀₁, z₀₂)`: over each `w`
in a polydisc around `(z₀ 1, z₀ 2)` there is a zero of `P` in `B(z₀, r)`, a common zero of `P` and
`Q`, so `elim P Q (w) = 0`. A polynomial vanishing on a polydisc is zero
(`MvPolynomial.funext_set`). The real sign-change lemma `exists_sign_change` (the former IVT route)
is kept.
-/

open Polynomial Filter Topology

namespace Erdos655.CPS

section Real

/-- `t ↦ P (z₀ + t e₀)` changes sign at a zero `z₀` with `∂₀P (z₀) ≠ 0`. -/
lemma exists_sign_change {P : MvPolynomial (Fin 3) ℝ} {z₀ : Fin 3 → ℝ}
    (hz₀ : MvPolynomial.eval z₀ P = 0)
    (hx : MvPolynomial.eval z₀ (MvPolynomial.pderiv 0 P) ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧
      0 < MvPolynomial.eval z₀ (MvPolynomial.pderiv 0 P) *
        MvPolynomial.eval (z₀ + ε • (Pi.single 0 1 : Fin 3 → ℝ)) P ∧
      MvPolynomial.eval z₀ (MvPolynomial.pderiv 0 P) *
        MvPolynomial.eval (z₀ + (-ε) • (Pi.single 0 1 : Fin 3 → ℝ)) P < 0 := by
  set e : Fin 3 → ℝ := Pi.single 0 1 with he
  set g := MvPolynomial.eval z₀ (MvPolynomial.pderiv 0 P) with hg
  obtain ⟨p, hp⟩ : ∃ p, p = restrictLine P z₀ e := ⟨_, rfl⟩
  have hp0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp, eval_restrictLine, zero_smul, add_zero]
    exact hz₀
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hp0
  have hq0 : q.eval 0 = g := by
    have h1 := eval_derivative_restrictLine P z₀ e 0
    rw [← hp, hq, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero] at h1
    rw [h1, Fin.sum_univ_three]
    simp [he, hg]
  have hpt : ∀ t, MvPolynomial.eval (z₀ + t • e) P = t * q.eval t := by
    intro t
    rw [← eval_restrictLine, ← hp, hq, Polynomial.eval_mul, Polynomial.eval_X]
  obtain ⟨δ, hδ, hδq⟩ := Metric.continuousAt_iff.mp (q.continuous.continuousAt (x := 0)) |g|
    (abs_pos.mpr hx)
  have hsign : ∀ t, |t| < δ → 0 < g * q.eval t := by
    intro t ht
    have := hδq (show dist t 0 < δ by rwa [Real.dist_eq, sub_zero])
    rw [Real.dist_eq, hq0] at this
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [abs_of_neg hneg] at this
      have := (abs_sub_lt_iff.mp this).1
      nlinarith
    · rw [abs_of_pos hpos] at this
      have := (abs_sub_lt_iff.mp this).2
      nlinarith
  refine ⟨min (δ / 2) (r / 2), lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt (by linarith), ?_, ?_⟩
  · have hm : 0 < min (δ / 2) (r / 2) := lt_min (by linarith) (by linarith)
    have hs := hsign (min (δ / 2) (r / 2)) (by
      rw [abs_of_pos hm]; exact (min_le_left _ _).trans_lt (by linarith))
    rw [hpt]
    nlinarith
  · have hm : 0 < min (δ / 2) (r / 2) := lt_min (by linarith) (by linarith)
    have hs := hsign (-min (δ / 2) (r / 2)) (by
      rw [abs_neg, abs_of_pos hm]; exact (min_le_left _ _).trans_lt (by linarith))
    rw [hpt]
    nlinarith

end Real

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The chart `x ↦ (P x, x₁, x₂)`. -/
noncomputable def chartF (P : MvPolynomial (Fin 3) 𝕜) (x : Fin 3 → 𝕜) : Fin 3 → 𝕜 :=
  ![MvPolynomial.eval x P, x 1, x 2]

/-- The derivative of `chartF P` at `z`: `h ↦ (∇P(z) · h, h₁, h₂)`. -/
noncomputable def chartCLM (P : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜) :
    (Fin 3 → 𝕜) →L[𝕜] (Fin 3 → 𝕜) :=
  ContinuousLinearMap.pi ![gradL P z, ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 2]

lemma chartCLM_apply (P : MvPolynomial (Fin 3) 𝕜) (z h : Fin 3 → 𝕜) :
    chartCLM P z h = ![D1 P z h, h 1, h 2] := by
  funext i
  fin_cases i
  · exact gradL_apply P z h
  · rfl
  · rfl

lemma hasStrictFDerivAt_chartF (P : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜) :
    HasStrictFDerivAt (chartF P) (chartCLM P z) z := by
  refine hasStrictFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · exact hasStrictFDerivAt_eval P z
  · exact hasStrictFDerivAt_apply 1 z
  · exact hasStrictFDerivAt_apply 2 z

/-- The chart has an invertible strict derivative at a point with `∂₀P ≠ 0`. -/
lemma exists_chart {P : MvPolynomial (Fin 3) 𝕜} {z : Fin 3 → 𝕜}
    (hx : MvPolynomial.eval z (MvPolynomial.pderiv 0 P) ≠ 0) :
    ∃ e : (Fin 3 → 𝕜) ≃L[𝕜] (Fin 3 → 𝕜),
      HasStrictFDerivAt (chartF P) (e : (Fin 3 → 𝕜) →L[𝕜] (Fin 3 → 𝕜)) z := by
  have hinj : Function.Injective (chartCLM P z : (Fin 3 → 𝕜) →ₗ[𝕜] (Fin 3 → 𝕜)) := by
    refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
    have hh' : chartCLM P z h = 0 := hh
    rw [chartCLM_apply] at hh'
    have e0 : D1 P z h = 0 := congrFun hh' 0
    have e1 : h 1 = 0 := congrFun hh' 1
    have e2 : h 2 = 0 := congrFun hh' 2
    rw [D1_eq, Fin.sum_univ_three, e1, e2] at e0
    have e0' : h 0 * MvPolynomial.eval z (MvPolynomial.pderiv 0 P) = 0 := by
      linear_combination e0
    exact vecFin3_ext ((mul_eq_zero.1 e0').resolve_right hx) e1 e2
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
  have he : ((LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv :
      (Fin 3 → 𝕜) →L[𝕜] (Fin 3 → 𝕜)) = chartCLM P z := ContinuousLinearMap.ext fun h => rfl
  rw [he]
  exact hasStrictFDerivAt_chartF P z

/-- L4: vanishing on an open piece of `Z P` near a point with `∂₀P ≠ 0` gives `P ∣ Q`. -/
theorem dvd_of_vanish_near {P Q : MvPolynomial (Fin 3) 𝕜} (hP : Irreducible P)
    {z₀ : Fin 3 → 𝕜} (hz₀ : z₀ ∈ zeroSet P)
    (hx : MvPolynomial.eval z₀ (MvPolynomial.pderiv 0 P) ≠ 0) {r : ℝ} (hr : 0 < r)
    (hQ : ∀ z ∈ zeroSet P ∩ Metric.ball z₀ r, MvPolynomial.eval z Q = 0) : P ∣ Q := by
  by_contra hPQ
  have hrel : IsRelPrime P Q := hP.isRelPrime_iff_not_dvd.mpr hPQ
  apply elim_ne_zero hrel
  obtain ⟨e, he⟩ := exists_chart (P := P) hx
  have himg : chartF P '' Metric.ball z₀ r ∈ 𝓝 (chartF P z₀) := by
    rw [← he.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (Metric.ball_mem_nhds z₀ hr)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 himg
  refine MvPolynomial.funext_set (fun i : Fin 2 => Metric.ball (z₀ i.succ) δ)
    (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hδ)) fun w hw => ?_
  rw [map_zero]
  have hw' : ∀ i : Fin 2, dist (w i) (z₀ i.succ) < δ := fun i => hw i (Set.mem_univ _)
  have hz₀' : MvPolynomial.eval z₀ P = 0 := hz₀
  have hmem : (![0, w 0, w 1] : Fin 3 → 𝕜) ∈ Metric.ball (chartF P z₀) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro b
    fin_cases b
    · simpa [chartF, hz₀'] using hδ
    · simpa [chartF] using hw' 0
    · simpa [chartF] using hw' 1
  obtain ⟨x, hxball, hxF⟩ := hδsub hmem
  have h0 : MvPolynomial.eval x P = 0 := by simpa [chartF] using congrFun hxF 0
  have h1 : x 1 = w 0 := by simpa [chartF] using congrFun hxF 1
  have h2 : x 2 = w 1 := by simpa [chartF] using congrFun hxF 2
  have hxw : (Fin.cons (x 0) w : Fin 3 → 𝕜) = x := by
    funext b
    refine Fin.cases rfl (fun i => ?_) b
    fin_cases i
    · exact h1.symm
    · exact h2.symm
  rw [← hxw] at h0 hxball
  exact eval_elim_eq_zero (x 0) w h0 (hQ _ ⟨h0, hxball⟩)

end Erdos655.CPS
