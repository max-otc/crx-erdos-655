module

public import Erdos655.CPS.Lines

@[expose] public section

/-!
# CPS L1 (Taylor part): directional derivatives of polynomials

`dD v Q = ∑ i, vᵢ ∂ᵢQ` is the derivative of `Q` along the constant vector `v`. The forms
`D1 Q z v`, `D2 Q z v w`, `D3 Q z u v w` are the first three Taylor forms of `Q` at `z`; they are
symmetric and multilinear. A line `a + t v` inside `Z P` kills `D1 P a v`, `D2 P a v v` and
`D3 P a v v v` (Taylor coefficients `k ≤ 3`). Polynomial evaluation has strict Fréchet derivative
`h ↦ D1 Q z h` and is `C^∞`. For a differentiable vector field `V`, the maps `x ↦ D1 Q x (V x)`
and `x ↦ D2 Q x (V x) (V x)` have explicit derivatives.

`tan1 P = (-∂₁P, ∂₀P, 0)` and `tan2 P = (-∂₂P, 0, ∂₀P)` are the polynomial tangent frame of `Z P`.

The algebra holds over a field `𝕜`; the calculus (`gradL`, `hasStrictFDerivAt_eval`, ...) over
`RCLike 𝕜`, with `𝕜`-linear derivatives. The real statements are the instances `𝕜 = ℝ`.
-/

open MvPolynomial

namespace Erdos655.CPS

variable {𝕜 : Type*}

section Algebra

variable [Field 𝕜]

/-! ### Directional derivative along a constant vector -/

/-- Derivative of `Q` along the constant vector `v`. -/
noncomputable def dD (v : Fin 3 → 𝕜) (Q : MvPolynomial (Fin 3) 𝕜) : MvPolynomial (Fin 3) 𝕜 :=
  ∑ i, C (v i) * pderiv i Q

lemma pderiv_dD (i : Fin 3) (v : Fin 3 → 𝕜) (Q : MvPolynomial (Fin 3) 𝕜) :
    pderiv i (dD v Q) = dD v (pderiv i Q) := by
  unfold dD
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_C_mul, pderiv_comm]

lemma dD_comm (v w : Fin 3 → 𝕜) (Q : MvPolynomial (Fin 3) 𝕜) :
    dD v (dD w Q) = dD w (dD v Q) := by
  unfold dD
  simp only [map_sum, pderiv_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_comm]
  ring

lemma eval_dD (z v : Fin 3 → 𝕜) (Q : MvPolynomial (Fin 3) 𝕜) :
    eval z (dD v Q) = ∑ i, v i * eval z (pderiv i Q) := by
  simp only [dD, map_sum, map_mul, eval_C]

lemma dD_add_vec (v w : Fin 3 → 𝕜) (Q : MvPolynomial (Fin 3) 𝕜) :
    dD (v + w) Q = dD v Q + dD w Q := by
  simp only [dD, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]

lemma dD_smul_vec (c : 𝕜) (v : Fin 3 → 𝕜) (Q : MvPolynomial (Fin 3) 𝕜) :
    dD (c • v) Q = C c * dD v Q := by
  simp only [dD, Pi.smul_apply, smul_eq_mul, C_mul, Finset.mul_sum, mul_assoc]

lemma dD_add (v : Fin 3 → 𝕜) (Q R : MvPolynomial (Fin 3) 𝕜) :
    dD v (Q + R) = dD v Q + dD v R := by
  simp only [dD, map_add, mul_add, Finset.sum_add_distrib]

lemma dD_C_mul (v : Fin 3 → 𝕜) (c : 𝕜) (Q : MvPolynomial (Fin 3) 𝕜) :
    dD v (C c * Q) = C c * dD v Q := by
  simp only [dD, pderiv_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Taylor forms -/

/-- First Taylor form `∇Q(z) · v`. -/
noncomputable def D1 (Q : MvPolynomial (Fin 3) 𝕜) (z v : Fin 3 → 𝕜) : 𝕜 := eval z (dD v Q)

/-- Second Taylor form (Hessian) `D²Q(z)(v, w)`. -/
noncomputable def D2 (Q : MvPolynomial (Fin 3) 𝕜) (z v w : Fin 3 → 𝕜) : 𝕜 :=
  eval z (dD v (dD w Q))

/-- Third Taylor form `D³Q(z)(u, v, w)`. -/
noncomputable def D3 (Q : MvPolynomial (Fin 3) 𝕜) (z u v w : Fin 3 → 𝕜) : 𝕜 :=
  eval z (dD u (dD v (dD w Q)))

lemma D1_eq (Q : MvPolynomial (Fin 3) 𝕜) (z v : Fin 3 → 𝕜) :
    D1 Q z v = ∑ i, v i * eval z (pderiv i Q) := eval_dD z v Q

lemma D2_eq (Q : MvPolynomial (Fin 3) 𝕜) (z v w : Fin 3 → 𝕜) :
    D2 Q z v w = ∑ i, v i * D1 (pderiv i Q) z w := by
  simp only [D2, D1, eval_dD, pderiv_dD]

lemma D3_eq (Q : MvPolynomial (Fin 3) 𝕜) (z u v w : Fin 3 → 𝕜) :
    D3 Q z u v w = ∑ i, u i * D2 (pderiv i Q) z v w := by
  simp only [D3, D2, eval_dD, pderiv_dD]

lemma D2_comm (Q : MvPolynomial (Fin 3) 𝕜) (z v w : Fin 3 → 𝕜) : D2 Q z v w = D2 Q z w v := by
  unfold D2
  rw [dD_comm]

lemma D3_comm12 (Q : MvPolynomial (Fin 3) 𝕜) (z u v w : Fin 3 → 𝕜) :
    D3 Q z u v w = D3 Q z v u w := by
  unfold D3
  rw [dD_comm u v]

lemma D3_comm23 (Q : MvPolynomial (Fin 3) 𝕜) (z u v w : Fin 3 → 𝕜) :
    D3 Q z u v w = D3 Q z u w v := by
  unfold D3
  rw [dD_comm v w]

lemma D1_add (Q : MvPolynomial (Fin 3) 𝕜) (z v w : Fin 3 → 𝕜) :
    D1 Q z (v + w) = D1 Q z v + D1 Q z w := by
  simp only [D1, dD_add_vec, map_add]

lemma D1_smul (Q : MvPolynomial (Fin 3) 𝕜) (z v : Fin 3 → 𝕜) (c : 𝕜) :
    D1 Q z (c • v) = c * D1 Q z v := by
  simp only [D1, dD_smul_vec, map_mul, eval_C]

lemma D2_add_right (Q : MvPolynomial (Fin 3) 𝕜) (z u v w : Fin 3 → 𝕜) :
    D2 Q z u (v + w) = D2 Q z u v + D2 Q z u w := by
  simp only [D2, dD_add_vec, dD_add, map_add]

lemma D2_smul_right (Q : MvPolynomial (Fin 3) 𝕜) (z u v : Fin 3 → 𝕜) (c : 𝕜) :
    D2 Q z u (c • v) = c * D2 Q z u v := by
  simp only [D2, dD_smul_vec, dD_C_mul, map_mul, eval_C]

lemma D2_add_left (Q : MvPolynomial (Fin 3) 𝕜) (z u v w : Fin 3 → 𝕜) :
    D2 Q z (v + w) u = D2 Q z v u + D2 Q z w u := by
  rw [D2_comm, D2_add_right, D2_comm Q z u v, D2_comm Q z u w]

lemma D2_smul_left (Q : MvPolynomial (Fin 3) 𝕜) (z u v : Fin 3 → 𝕜) (c : 𝕜) :
    D2 Q z (c • v) u = c * D2 Q z v u := by
  rw [D2_comm, D2_smul_right, D2_comm]

lemma D2_pair (Q : MvPolynomial (Fin 3) 𝕜) (z e f : Fin 3 → 𝕜) (a b : 𝕜) :
    D2 Q z (a • e + b • f) (a • e + b • f) =
      a ^ 2 * D2 Q z e e + 2 * a * b * D2 Q z e f + b ^ 2 * D2 Q z f f := by
  have h : ∀ R, dD f (dD e R) = dD e (dD f R) := fun R => dD_comm f e R
  simp only [D2, dD_add_vec, dD_smul_vec, dD_add, dD_C_mul, h, map_add, map_mul, eval_C]
  ring

lemma D3_pair (Q : MvPolynomial (Fin 3) 𝕜) (z e f : Fin 3 → 𝕜) (a b : 𝕜) :
    D3 Q z (a • e + b • f) (a • e + b • f) (a • e + b • f) =
      a ^ 3 * D3 Q z e e e + 3 * a ^ 2 * b * D3 Q z e e f + 3 * a * b ^ 2 * D3 Q z e f f +
        b ^ 3 * D3 Q z f f f := by
  have h : ∀ R, dD f (dD e R) = dD e (dD f R) := fun R => dD_comm f e R
  simp only [D3, dD_add_vec, dD_smul_vec, dD_add, dD_C_mul, h, map_add, map_mul, eval_C]
  ring

lemma D2_smul_smul (Q : MvPolynomial (Fin 3) 𝕜) (z v w : Fin 3 → 𝕜) (c d : 𝕜) :
    D2 Q z (c • v) (d • w) = c * d * D2 Q z v w := by
  rw [D2_smul_left, D2_smul_right]
  ring

lemma D3_smul (Q : MvPolynomial (Fin 3) 𝕜) (z v : Fin 3 → 𝕜) (c : 𝕜) :
    D3 Q z (c • v) (c • v) (c • v) = c ^ 3 * D3 Q z v v v := by
  simp only [D3, dD_smul_vec, dD_C_mul, map_mul, eval_C]
  ring

/-! ### Taylor coefficients along a line (`k ≤ 3`) -/

lemma restrictLine_dD (Q : MvPolynomial (Fin 3) 𝕜) (a v : Fin 3 → 𝕜) :
    restrictLine (dD v Q) a v = Polynomial.derivative (restrictLine Q a v) := by
  rw [derivative_restrictLine]
  simp only [dD, restrictLine, map_sum, map_mul, aeval_C, Polynomial.algebraMap_eq]

lemma restrictLine_eq_zero_of_subset [CharZero 𝕜] {P : MvPolynomial (Fin 3) 𝕜} {a v : Fin 3 → 𝕜}
    (h : line a v ⊆ zeroSet P) : restrictLine P a v = 0 :=
  Polynomial.funext fun t => by
    rw [eval_restrictLine, Polynomial.eval_zero]
    exact h ⟨t, rfl⟩

lemma restrictLine_iterate_dD_eq_zero [CharZero 𝕜] {P : MvPolynomial (Fin 3) 𝕜} {a v : Fin 3 → 𝕜}
    (h : line a v ⊆ zeroSet P) (k : ℕ) : restrictLine ((dD v)^[k] P) a v = 0 := by
  induction k with
  | zero => exact restrictLine_eq_zero_of_subset h
  | succ k ih =>
    rw [Function.iterate_succ_apply', restrictLine_dD, ih, Polynomial.derivative_zero]

lemma eval_iterate_dD_eq_zero [CharZero 𝕜] {P : MvPolynomial (Fin 3) 𝕜} {a v : Fin 3 → 𝕜}
    (h : line a v ⊆ zeroSet P) (k : ℕ) : eval a ((dD v)^[k] P) = 0 := by
  have := congrArg (Polynomial.eval 0) (restrictLine_iterate_dD_eq_zero h k)
  rwa [eval_restrictLine, zero_smul, add_zero, Polynomial.eval_zero] at this

/-- L1, Taylor coefficients `k = 1, 2, 3`: a line in `Z P` kills the first three Taylor forms
along its direction. -/
theorem taylor_of_line_subset [CharZero 𝕜] {P : MvPolynomial (Fin 3) 𝕜} {a v : Fin 3 → 𝕜}
    (h : line a v ⊆ zeroSet P) : D1 P a v = 0 ∧ D2 P a v v = 0 ∧ D3 P a v v v = 0 :=
  ⟨eval_iterate_dD_eq_zero h 1, eval_iterate_dD_eq_zero h 2, eval_iterate_dD_eq_zero h 3⟩

lemma line_shift (a v : Fin 3 → 𝕜) (t : 𝕜) : line (a + t • v) v = line a v := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨t + s, ?_⟩
    show a + (t + s) • v = a + t • v + s • v
    rw [add_smul]
    abel
  · rintro ⟨s, rfl⟩
    refine ⟨s - t, ?_⟩
    show a + t • v + (s - t) • v = a + s • v
    rw [sub_smul]
    abel

lemma line_smul (a v : Fin 3 → 𝕜) {c : 𝕜} (hc : c ≠ 0) : line a (c • v) = line a v := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s * c, ?_⟩
    show a + (s * c) • v = a + s • c • v
    rw [smul_smul]
  · rintro ⟨s, rfl⟩
    refine ⟨s / c, ?_⟩
    show a + (s / c) • c • v = a + s • v
    rw [smul_smul, div_mul_cancel₀ s hc]

lemma line_eq_of_mem {a v z : Fin 3 → 𝕜} (hz : z ∈ line a v) : line z v = line a v := by
  obtain ⟨t, rfl⟩ := hz
  exact line_shift a v t

/-- Tangency at every point of a line contained in `Z P`. -/
lemma D1_eq_zero_of_line [CharZero 𝕜] {P : MvPolynomial (Fin 3) 𝕜} {a v z : Fin 3 → 𝕜}
    (h : line a v ⊆ zeroSet P) (hz : z ∈ line a v) : D1 P z v = 0 :=
  (taylor_of_line_subset ((line_eq_of_mem hz).symm ▸ h)).1

/-! ### Polynomial tangent frame -/

/-- Evaluation of a polynomial vector field. -/
noncomputable def vecEval (z : Fin 3 → 𝕜) (E : Fin 3 → MvPolynomial (Fin 3) 𝕜) : Fin 3 → 𝕜 :=
  fun i => eval z (E i)

@[simp] lemma vecEval_apply (z : Fin 3 → 𝕜) (E : Fin 3 → MvPolynomial (Fin 3) 𝕜) (i : Fin 3) :
    vecEval z E i = eval z (E i) := rfl

/-- First tangent field `(-∂₁P, ∂₀P, 0)`. -/
noncomputable def tan1 (P : MvPolynomial (Fin 3) 𝕜) : Fin 3 → MvPolynomial (Fin 3) 𝕜 :=
  ![-pderiv 1 P, pderiv 0 P, 0]

/-- Second tangent field `(-∂₂P, 0, ∂₀P)`. -/
noncomputable def tan2 (P : MvPolynomial (Fin 3) 𝕜) : Fin 3 → MvPolynomial (Fin 3) 𝕜 :=
  ![-pderiv 2 P, 0, pderiv 0 P]

@[simp] lemma tan1_zero (P : MvPolynomial (Fin 3) 𝕜) : tan1 P 0 = -pderiv 1 P := rfl
@[simp] lemma tan1_one (P : MvPolynomial (Fin 3) 𝕜) : tan1 P 1 = pderiv 0 P := rfl
@[simp] lemma tan1_two (P : MvPolynomial (Fin 3) 𝕜) : tan1 P 2 = 0 := rfl
@[simp] lemma tan2_zero (P : MvPolynomial (Fin 3) 𝕜) : tan2 P 0 = -pderiv 2 P := rfl
@[simp] lemma tan2_one (P : MvPolynomial (Fin 3) 𝕜) : tan2 P 1 = 0 := rfl
@[simp] lemma tan2_two (P : MvPolynomial (Fin 3) 𝕜) : tan2 P 2 = pderiv 0 P := rfl

lemma vecFin3_ext {x y : Fin 3 → 𝕜} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma D1_tan1 (P : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜) : D1 P z (vecEval z (tan1 P)) = 0 := by
  simp only [D1_eq, Fin.sum_univ_three, vecEval_apply, tan1_zero, tan1_one, tan1_two, map_neg,
    map_zero]
  ring

lemma D1_tan2 (P : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜) : D1 P z (vecEval z (tan2 P)) = 0 := by
  simp only [D1_eq, Fin.sum_univ_three, vecEval_apply, tan2_zero, tan2_one, tan2_two, map_neg,
    map_zero]
  ring

/-- A tangent vector is a combination of the tangent frame (scaled by `∂₀P`). -/
lemma tangent_decomp {P : MvPolynomial (Fin 3) 𝕜} {z v : Fin 3 → 𝕜} (hv : D1 P z v = 0) :
    eval z (pderiv 0 P) • v = v 1 • vecEval z (tan1 P) + v 2 • vecEval z (tan2 P) := by
  rw [D1_eq, Fin.sum_univ_three] at hv
  refine vecFin3_ext ?_ ?_ ?_ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecEval_apply, tan1_zero, tan1_one,
      tan1_two, tan2_zero, tan2_one, tan2_two, map_neg, map_zero]
  · linear_combination hv
  · ring
  · ring

/-- Tangent vectors with the same last two coordinates are equal (where `∂₀P ≠ 0`). -/
lemma tangent_eq_of_proj {P : MvPolynomial (Fin 3) 𝕜} {z v w : Fin 3 → 𝕜}
    (hx : eval z (pderiv 0 P) ≠ 0) (hv : D1 P z v = 0) (hw : D1 P z w = 0) (h1 : v 1 = w 1)
    (h2 : v 2 = w 2) : v = w := by
  have e := tangent_decomp hv
  rw [h1, h2, ← tangent_decomp hw] at e
  exact smul_right_injective _ hx e

/-- A nonzero tangent vector has nonzero projection to the last two coordinates. -/
lemma tangent_proj_ne_zero {P : MvPolynomial (Fin 3) 𝕜} {z v : Fin 3 → 𝕜}
    (hx : eval z (pderiv 0 P) ≠ 0) (hv : D1 P z v = 0) (hv0 : v ≠ 0) : v 1 ≠ 0 ∨ v 2 ≠ 0 := by
  by_contra h
  push Not at h
  apply hv0
  refine tangent_eq_of_proj hx hv (by simp [D1_eq]) ?_ ?_
  · rw [h.1]; rfl
  · rw [h.2]; rfl

/-- Two tangent vectors with vanishing `2 × 2` determinant of their last two coordinates are
parallel. -/
lemma tangent_parallel {P : MvPolynomial (Fin 3) 𝕜} {z v w : Fin 3 → 𝕜}
    (hx : eval z (pderiv 0 P) ≠ 0) (hv : D1 P z v = 0) (hw : D1 P z w = 0) (hv0 : v ≠ 0)
    (hdet : v 1 * w 2 - v 2 * w 1 = 0) : ∃ c : 𝕜, w = c • v := by
  rcases tangent_proj_ne_zero hx hv hv0 with h1 | h2
  · refine ⟨w 1 / v 1, tangent_eq_of_proj hx hw (by rw [D1_smul, hv, mul_zero]) ?_ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hdet
  · refine ⟨w 2 / v 2, tangent_eq_of_proj hx hw (by rw [D1_smul, hv, mul_zero]) ?_ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -hdet
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp

/-! ### Polynomial Hessians on vector fields -/

/-- `D²P(E, F)` for polynomial vector fields, as a polynomial. -/
noncomputable def hess2 (P : MvPolynomial (Fin 3) 𝕜) (E F : Fin 3 → MvPolynomial (Fin 3) 𝕜) :
    MvPolynomial (Fin 3) 𝕜 :=
  ∑ i, E i * ∑ j, F j * pderiv j (pderiv i P)

/-- `D³P(E, F, G)` for polynomial vector fields, as a polynomial. -/
noncomputable def hess3 (P : MvPolynomial (Fin 3) 𝕜) (E F G : Fin 3 → MvPolynomial (Fin 3) 𝕜) :
    MvPolynomial (Fin 3) 𝕜 :=
  ∑ i, E i * ∑ j, F j * ∑ k, G k * pderiv k (pderiv j (pderiv i P))

lemma eval_hess2 (P : MvPolynomial (Fin 3) 𝕜) (E F : Fin 3 → MvPolynomial (Fin 3) 𝕜)
    (z : Fin 3 → 𝕜) : eval z (hess2 P E F) = D2 P z (vecEval z E) (vecEval z F) := by
  simp only [hess2, D2_eq, D1_eq, vecEval_apply, map_sum, map_mul]

lemma eval_hess3 (P : MvPolynomial (Fin 3) 𝕜) (E F G : Fin 3 → MvPolynomial (Fin 3) 𝕜)
    (z : Fin 3 → 𝕜) :
    eval z (hess3 P E F G) = D3 P z (vecEval z E) (vecEval z F) (vecEval z G) := by
  simp only [hess3, D3_eq, D2_eq, D1_eq, vecEval_apply, map_sum, map_mul]

/-! ### Degree bounds -/

lemma totalDegree_pderiv_le (i : Fin 3) (P : MvPolynomial (Fin 3) 𝕜) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [id, Finsupp.coe_tsub, Pi.sub_apply]
  exact Nat.sub_le _ _

end Algebra

/-! ### Analysis: derivatives of polynomial evaluation -/

section Analysis

variable [RCLike 𝕜]

/-- Gradient of `Q` at `z`, as a continuous linear map. -/
noncomputable def gradL (Q : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜) : (Fin 3 → 𝕜) →L[𝕜] 𝕜 :=
  ∑ i, eval z (pderiv i Q) • ContinuousLinearMap.proj i

lemma gradL_apply (Q : MvPolynomial (Fin 3) 𝕜) (z h : Fin 3 → 𝕜) : gradL Q z h = D1 Q z h := by
  simp only [gradL, D1_eq, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_proj, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Polynomial evaluation has strict Fréchet derivative `h ↦ ∇Q(z) · h`. -/
theorem hasStrictFDerivAt_eval (Q : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜) :
    HasStrictFDerivAt (fun x => eval x Q) (gradL Q z) z := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : gradL (C c) z = 0 := ContinuousLinearMap.ext fun h => by
      rw [gradL_apply, ContinuousLinearMap.zero_apply, D1_eq]
      simp
    simpa [h0] using hasStrictFDerivAt_const c z
  | add p q hp hq =>
    have hs : gradL (p + q) z = gradL p z + gradL q z := ContinuousLinearMap.ext fun h => by
      rw [ContinuousLinearMap.add_apply, gradL_apply, gradL_apply, gradL_apply, D1_eq, D1_eq,
        D1_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, mul_add]
    rw [hs]
    convert hp.add hq using 1
    funext x
    simp
  | mul_X p i hp =>
    have h := hp.mul (hasStrictFDerivAt_apply i z)
    have hf : (fun x => eval x (p * X i)) = fun y => eval y p * y i := by
      funext x
      simp
    have hg : gradL (p * X i) z =
        eval z p • ContinuousLinearMap.proj i + z i • gradL p z := by
      refine ContinuousLinearMap.ext fun h => ?_
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply, gradL_apply, gradL_apply, ContinuousLinearMap.proj_apply,
        D1_eq, D1_eq]
      simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, smul_eq_mul]
      fin_cases i <;> simp [Fin.sum_univ_three, Pi.single_apply] <;> ring
    rw [hf, hg]
    exact h

theorem hasFDerivAt_eval (Q : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜) :
    HasFDerivAt (fun x => eval x Q) (gradL Q z) z :=
  (hasStrictFDerivAt_eval Q z).hasFDerivAt

theorem contDiff_eval (Q : MvPolynomial (Fin 3) 𝕜) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (fun x : Fin 3 → 𝕜 => eval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff 𝕜 n fun _ : Fin 3 → 𝕜 => c)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff 𝕜 n (fun x : Fin 3 → 𝕜 => x i) := contDiff_pi.1 contDiff_id i
    simpa using hp.mul hi

theorem contDiff_vecEval (E : Fin 3 → MvPolynomial (Fin 3) 𝕜) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (fun x : Fin 3 → 𝕜 => vecEval x E) :=
  contDiff_pi.2 fun i => contDiff_eval (E i)

theorem continuous_eval' (Q : MvPolynomial (Fin 3) 𝕜) :
    Continuous (fun x : Fin 3 → 𝕜 => eval x Q) :=
  MvPolynomial.continuous_eval Q

/-- Derivative of `x ↦ D1 Q x (V x)` for a differentiable vector field `V`. -/
lemma hasFDerivAt_D1_field (Q : MvPolynomial (Fin 3) 𝕜) {V : (Fin 3 → 𝕜) → (Fin 3 → 𝕜)}
    {V' : (Fin 3 → 𝕜) →L[𝕜] (Fin 3 → 𝕜)} {z : Fin 3 → 𝕜} (hV : HasFDerivAt V V' z) :
    ∃ F' : (Fin 3 → 𝕜) →L[𝕜] 𝕜, HasFDerivAt (fun x => D1 Q x (V x)) F' z ∧
      ∀ h, F' h = D1 Q z (V' h) + D2 Q z (V z) h := by
  have hcomp : ∀ i, HasFDerivAt (fun x => V x i) ((ContinuousLinearMap.proj i).comp V') z :=
    fun i => hasFDerivAt_pi'.1 hV i
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      HasFDerivAt (fun x => V x i * eval x (pderiv i Q))
        (V z i • gradL (pderiv i Q) z +
          eval z (pderiv i Q) • (ContinuousLinearMap.proj i).comp V') z :=
    fun i _ => (hcomp i).mul (hasFDerivAt_eval (pderiv i Q) z)
  refine ⟨_, (HasFDerivAt.fun_sum hterm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => D1_eq Q x (V x)), fun h => ?_⟩
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, gradL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [D1_eq Q z (V' h), D2_eq Q z (V z) h]
  simp only [Fin.sum_univ_three]
  ring

/-- Derivative of `x ↦ D2 Q x (V x) (V x)` for a differentiable vector field `V`. -/
lemma hasFDerivAt_D2_field (Q : MvPolynomial (Fin 3) 𝕜) {V : (Fin 3 → 𝕜) → (Fin 3 → 𝕜)}
    {V' : (Fin 3 → 𝕜) →L[𝕜] (Fin 3 → 𝕜)} {z : Fin 3 → 𝕜} (hV : HasFDerivAt V V' z) :
    ∃ G' : (Fin 3 → 𝕜) →L[𝕜] 𝕜, HasFDerivAt (fun x => D2 Q x (V x) (V x)) G' z ∧
      ∀ h, G' h = D2 Q z (V' h) (V z) + D2 Q z (V z) (V' h) + D3 Q z (V z) (V z) h := by
  have hcomp : ∀ i, HasFDerivAt (fun x => V x i) ((ContinuousLinearMap.proj i).comp V') z :=
    fun i => hasFDerivAt_pi'.1 hV i
  choose F' hF' hF'app using fun i : Fin 3 => hasFDerivAt_D1_field (pderiv i Q) hV
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      HasFDerivAt (fun x => V x i * D1 (pderiv i Q) x (V x))
        (V z i • F' i + D1 (pderiv i Q) z (V z) • (ContinuousLinearMap.proj i).comp V') z :=
    fun i _ => (hcomp i).mul (hF' i)
  refine ⟨_, (HasFDerivAt.fun_sum hterm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => D2_eq Q x (V x) (V x)), fun h => ?_⟩
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hF'app]
  rw [D2_eq Q z (V' h) (V z), D2_eq Q z (V z) (V' h), D3_eq]
  simp only [Fin.sum_univ_three]
  ring

/-- A derivative of a function vanishing near `z` is zero. -/
lemma clm_eq_zero_of_eventually_zero {f : (Fin 3 → 𝕜) → 𝕜} {f' : (Fin 3 → 𝕜) →L[𝕜] 𝕜}
    {z : Fin 3 → 𝕜} (hf : HasFDerivAt f f' z) (h0 : ∀ᶠ x in nhds z, f x = 0) : f' = 0 :=
  hf.unique ((hasFDerivAt_const (0 : 𝕜) z).congr_of_eventuallyEq h0)

end Analysis

end Erdos655.CPS
