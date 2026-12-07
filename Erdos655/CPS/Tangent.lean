module

public import Erdos655.CPS.Taylor

@[expose] public section

/-!
# CPS L5: tangent-chart polynomials

On the tangent frame `e₁ = tan1 P`, `e₂ = tan2 P` of `Z P`:
`f₂(a,b) = D²P(ae₁+be₂, ae₁+be₂) = A a² + 2B ab + C b²` and
`f₃(a,b) = D³P(ae₁+be₂)³ = D a³ + 3E a²b + 3F ab² + G b³`.
`f2coef P = (A, B, C)` (degree `≤ 3d`), `disc2 P = B² - AC` (degree `≤ 6d`), and `divMinors P` are
the four `3 × 3` minors of the rows `(A, 2B, C, 0)`, `(0, A, 2B, C)`, `(D, 3E, 3F, G)`
(degree `≤ 10d`).

`two_lines_dichotomy`: two distinct lines of `Z P` through a smooth point give `A = B = C = 0`, or
`N > 0` and all minors zero (both Veronese vectors of the two directions lie in the kernel).
`f3_root_of_minors`: `N > 0`, zero minors and `f₂(r) = 0` give `f₃(r) = 0` (for every pair of
columns, `δ_{pq} f₃(r)` is a combination of the minors and `f₂(r)`).

Over a field `𝕜` (`two_lines_dichotomyK`, `f3_root_of_minorsK`), `N > 0` becomes
`N ≠ 0 ∧ IsSquare N`: with `Δ = a₁b₂ - a₂b₁`, `N Δ² = H²` for `H = D²P(v₁, v₂)` in frame
coordinates. The real statements are corollaries (`pos_of_ne_zero_isSquare`).
-/

open MvPolynomial

namespace Erdos655.CPS

variable {𝕜 : Type*} [Field 𝕜]

/-- `A, B, C`: the Hessian of `P` on the tangent frame. Degree `≤ 3d`. -/
noncomputable def f2coef (P : MvPolynomial (Fin 3) 𝕜) : Fin 3 → MvPolynomial (Fin 3) 𝕜 :=
  ![hess2 P (tan1 P) (tan1 P), hess2 P (tan1 P) (tan2 P), hess2 P (tan2 P) (tan2 P)]

/-- `D, E, F, G`: the third derivative of `P` on the tangent frame. Degree `≤ 4d`. -/
noncomputable def f3coef (P : MvPolynomial (Fin 3) 𝕜) : Fin 4 → MvPolynomial (Fin 3) 𝕜 :=
  ![hess3 P (tan1 P) (tan1 P) (tan1 P), hess3 P (tan1 P) (tan1 P) (tan2 P),
    hess3 P (tan1 P) (tan2 P) (tan2 P), hess3 P (tan2 P) (tan2 P) (tan2 P)]

/-- `N = B² - AC`. Degree `≤ 6d`. -/
noncomputable def disc2 (P : MvPolynomial (Fin 3) 𝕜) : MvPolynomial (Fin 3) 𝕜 :=
  f2coef P 1 ^ 2 - f2coef P 0 * f2coef P 2

/-- Rows `(A, 2B, C, 0)`, `(0, A, 2B, C)`, `(D, 3E, 3F, G)`. -/
noncomputable def divMat (P : MvPolynomial (Fin 3) 𝕜) : Matrix (Fin 3) (Fin 4) (MvPolynomial (Fin 3) 𝕜) :=
  !![f2coef P 0, C 2 * f2coef P 1, f2coef P 2, 0;
     0, f2coef P 0, C 2 * f2coef P 1, f2coef P 2;
     f3coef P 0, C 3 * f3coef P 1, C 3 * f3coef P 2, f3coef P 3]

/-- The four `3 × 3` minors of `divMat P` (minor `k` deletes column `k`). Degree `≤ 10d`. -/
noncomputable def divMinors (P : MvPolynomial (Fin 3) 𝕜) (k : Fin 4) : MvPolynomial (Fin 3) 𝕜 :=
  ((divMat P).submatrix id k.succAbove).det

/-- `f₂ P z (a, b) = A a² + 2B ab + C b²` at `z`. -/
noncomputable def f₂ (P : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜) (r : 𝕜 × 𝕜) : 𝕜 :=
  eval z (f2coef P 0) * r.1 ^ 2 + 2 * eval z (f2coef P 1) * r.1 * r.2 +
    eval z (f2coef P 2) * r.2 ^ 2

/-- `f₃ P z (a, b) = D a³ + 3E a²b + 3F ab² + G b³` at `z`. -/
noncomputable def f₃ (P : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜) (r : 𝕜 × 𝕜) : 𝕜 :=
  eval z (f3coef P 0) * r.1 ^ 3 + 3 * eval z (f3coef P 1) * r.1 ^ 2 * r.2 +
    3 * eval z (f3coef P 2) * r.1 * r.2 ^ 2 + eval z (f3coef P 3) * r.2 ^ 3

/-! ### Evaluation -/

section Eval

variable (P : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜)

lemma eval_f2coef_zero :
    eval z (f2coef P 0) = D2 P z (vecEval z (tan1 P)) (vecEval z (tan1 P)) :=
  eval_hess2 P _ _ z

lemma eval_f2coef_one :
    eval z (f2coef P 1) = D2 P z (vecEval z (tan1 P)) (vecEval z (tan2 P)) :=
  eval_hess2 P _ _ z

lemma eval_f2coef_two :
    eval z (f2coef P 2) = D2 P z (vecEval z (tan2 P)) (vecEval z (tan2 P)) :=
  eval_hess2 P _ _ z

lemma eval_f3coef_zero :
    eval z (f3coef P 0) =
      D3 P z (vecEval z (tan1 P)) (vecEval z (tan1 P)) (vecEval z (tan1 P)) :=
  eval_hess3 P _ _ _ z

lemma eval_f3coef_one :
    eval z (f3coef P 1) =
      D3 P z (vecEval z (tan1 P)) (vecEval z (tan1 P)) (vecEval z (tan2 P)) :=
  eval_hess3 P _ _ _ z

lemma eval_f3coef_two :
    eval z (f3coef P 2) =
      D3 P z (vecEval z (tan1 P)) (vecEval z (tan2 P)) (vecEval z (tan2 P)) :=
  eval_hess3 P _ _ _ z

lemma eval_f3coef_three :
    eval z (f3coef P 3) =
      D3 P z (vecEval z (tan2 P)) (vecEval z (tan2 P)) (vecEval z (tan2 P)) :=
  eval_hess3 P _ _ _ z

lemma eval_disc2 :
    eval z (disc2 P) = eval z (f2coef P 1) ^ 2 - eval z (f2coef P 0) * eval z (f2coef P 2) := by
  simp only [disc2, map_sub, map_pow, map_mul]

/-- `f₂` is the Hessian on `a e₁ + b e₂`. -/
lemma f₂_eq (a b : 𝕜) :
    f₂ P z (a, b) = D2 P z (a • vecEval z (tan1 P) + b • vecEval z (tan2 P))
      (a • vecEval z (tan1 P) + b • vecEval z (tan2 P)) := by
  rw [D2_pair, f₂, eval_f2coef_zero, eval_f2coef_one, eval_f2coef_two]
  ring

/-- `f₃` is the third derivative on `a e₁ + b e₂`. -/
lemma f₃_eq (a b : 𝕜) :
    f₃ P z (a, b) = D3 P z (a • vecEval z (tan1 P) + b • vecEval z (tan2 P))
      (a • vecEval z (tan1 P) + b • vecEval z (tan2 P))
      (a • vecEval z (tan1 P) + b • vecEval z (tan2 P)) := by
  rw [D3_pair, f₃, eval_f3coef_zero, eval_f3coef_one, eval_f3coef_two, eval_f3coef_three]
  ring

/-- For a tangent `v`, `f₂ (v₁, v₂) = (∂₀P)² D²P(v, v)`. -/
lemma f₂_tangent {v : Fin 3 → 𝕜} (hv : D1 P z v = 0) :
    f₂ P z (v 1, v 2) = eval z (pderiv 0 P) ^ 2 * D2 P z v v := by
  rw [f₂_eq, ← tangent_decomp hv, D2_smul_smul]
  ring

/-- For a tangent `v`, `f₃ (v₁, v₂) = (∂₀P)³ D³P(v, v, v)`. -/
lemma f₃_tangent {v : Fin 3 → 𝕜} (hv : D1 P z v = 0) :
    f₃ P z (v 1, v 2) = eval z (pderiv 0 P) ^ 3 * D3 P z v v v := by
  rw [f₃_eq, ← tangent_decomp hv, D3_smul]

end Eval

/-! ### The scalar matrix -/

/-- The real matrix with rows `(A, 2B, C, 0)`, `(0, A, 2B, C)`, `(D, 3E, 3F, G)`. -/
def divMatR (A B C D E F G : 𝕜) : Matrix (Fin 3) (Fin 4) 𝕜 :=
  !![A, 2 * B, C, 0; 0, A, 2 * B, C; D, 3 * E, 3 * F, G]

lemma divMat_map_eval (P : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜) :
    (divMat P).map (eval z) = divMatR (eval z (f2coef P 0)) (eval z (f2coef P 1))
      (eval z (f2coef P 2)) (eval z (f3coef P 0)) (eval z (f3coef P 1)) (eval z (f3coef P 2))
      (eval z (f3coef P 3)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [divMat, divMatR]

lemma eval_divMinors (P : MvPolynomial (Fin 3) 𝕜) (z : Fin 3 → 𝕜) (k : Fin 4) :
    eval z (divMinors P k) = ((divMatR (eval z (f2coef P 0)) (eval z (f2coef P 1))
      (eval z (f2coef P 2)) (eval z (f3coef P 0)) (eval z (f3coef P 1)) (eval z (f3coef P 2))
      (eval z (f3coef P 3))).submatrix id k.succAbove).det := by
  rw [divMinors, RingHom.map_det, RingHom.mapMatrix_apply, ← divMat_map_eval,
    Matrix.submatrix_map]

section Minors

variable (A B C D E F G : 𝕜)

lemma minorR_zero : ((divMatR A B C D E F G).submatrix id (Fin.succAbove 0)).det =
    2 * B * (2 * B) * G - 2 * B * C * (3 * F) - C * A * G + C * C * (3 * E) +
      0 * A * (3 * F) - 0 * (2 * B) * (3 * E) := by
  rw [Matrix.det_fin_three]
  rfl

lemma minorR_one : ((divMatR A B C D E F G).submatrix id (Fin.succAbove 1)).det =
    A * (2 * B) * G - A * C * (3 * F) - C * 0 * G + C * C * D + 0 * 0 * (3 * F) -
      0 * (2 * B) * D := by
  rw [Matrix.det_fin_three]
  rfl

lemma minorR_two : ((divMatR A B C D E F G).submatrix id (Fin.succAbove 2)).det =
    A * A * G - A * C * (3 * E) - 2 * B * 0 * G + 2 * B * C * D + 0 * 0 * (3 * E) -
      0 * A * D := by
  rw [Matrix.det_fin_three]
  rfl

lemma minorR_three : ((divMatR A B C D E F G).submatrix id (Fin.succAbove 3)).det =
    A * A * (3 * F) - A * (2 * B) * (3 * E) - 2 * B * 0 * (3 * F) + 2 * B * (2 * B) * D +
      C * 0 * (3 * E) - C * A * D := by
  rw [Matrix.det_fin_three]
  rfl

end Minors

/-- A nonzero real square is positive. -/
lemma pos_of_ne_zero_isSquare {x : ℝ} (h0 : x ≠ 0) (hs : IsSquare x) : 0 < x := by
  obtain ⟨r, rfl⟩ := hs
  exact lt_of_le_of_ne (mul_self_nonneg r) (Ne.symm h0)

/-- Scalar core of `f3_root_of_minorsK`. -/
lemma f3_root_scalarK [CharZero 𝕜] {A B C D E F G a b : 𝕜} (hN : B ^ 2 - A * C ≠ 0)
    (hM : ∀ k : Fin 4, ((divMatR A B C D E F G).submatrix id k.succAbove).det = 0)
    (hr : A * a ^ 2 + 2 * B * a * b + C * b ^ 2 = 0) :
    D * a ^ 3 + 3 * E * a ^ 2 * b + 3 * F * a * b ^ 2 + G * b ^ 3 = 0 := by
  have h0 := hM 0
  have h1 := hM 1
  have h2 := hM 2
  have h3 := hM 3
  rw [minorR_zero] at h0
  rw [minorR_one] at h1
  rw [minorR_two] at h2
  rw [minorR_three] at h3
  set f3 := D * a ^ 3 + 3 * E * a ^ 2 * b + 3 * F * a * b ^ 2 + G * b ^ 3 with hf3
  have hA : A ^ 2 * f3 = 0 := by
    linear_combination (a * b ^ 2) * h3 + b ^ 3 * h2 + (3 * E * A * b - D * (2 * B * b - A * a)) * hr
  have hC : C ^ 2 * f3 = 0 := by
    linear_combination a ^ 3 * h1 + a ^ 2 * b * h0 + (3 * F * C * a + G * (C * b - 2 * B * a)) * hr
  have hB : (4 * B ^ 2 - A * C) * f3 = 0 := by
    linear_combination a ^ 3 * h3 + b ^ 3 * h0 +
      (-(3 * E * (C * b - 2 * B * a)) + 3 * F * (2 * B * b - A * a)) * hr
  by_contra hf
  have hA0 : A = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 hA).resolve_right hf)
  have hC0 : C = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 hC).resolve_right hf)
  have hB0 := (mul_eq_zero.1 hB).resolve_right hf
  subst hA0 hC0
  apply hN
  have h4 : (4 : 𝕜) * (B ^ 2 - 0 * 0) = 0 := by linear_combination hB0
  exact (mul_eq_zero.1 h4).resolve_left (by norm_num)

/-- Scalar core of `f3_root_of_minors`. -/
lemma f3_root_scalar {A B C D E F G a b : ℝ} (hN : 0 < B ^ 2 - A * C)
    (hM : ∀ k : Fin 4, ((divMatR A B C D E F G).submatrix id k.succAbove).det = 0)
    (hr : A * a ^ 2 + 2 * B * a * b + C * b ^ 2 = 0) :
    D * a ^ 3 + 3 * E * a ^ 2 * b + 3 * F * a * b ^ 2 + G * b ^ 3 = 0 :=
  f3_root_scalarK hN.ne' hM hr

/-- `ver a b = (a³, a²b, ab², b³)`. -/
def ver (a b : 𝕜) : Fin 4 → 𝕜 := ![a ^ 3, a ^ 2 * b, a * b ^ 2, b ^ 3]

lemma divMatR_mulVec_ver (A B C D E F G a b : 𝕜) :
    Matrix.mulVec (divMatR A B C D E F G) (ver a b) = ![a * (A * a ^ 2 + 2 * B * a * b + C * b ^ 2),
      b * (A * a ^ 2 + 2 * B * a * b + C * b ^ 2),
      D * a ^ 3 + 3 * E * a ^ 2 * b + 3 * F * a * b ^ 2 + G * b ^ 3] := by
  ext i
  fin_cases i <;> simp [divMatR, ver, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma ver_indep {a₁ b₁ a₂ b₂ : 𝕜} (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0) (s t : 𝕜)
    (h : s • ver a₁ b₁ + t • ver a₂ b₂ = 0) : s = 0 ∧ t = 0 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  simp only [ver, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0 e1 e2 e3
  change s * a₁ ^ 3 + t * a₂ ^ 3 = 0 at e0
  change s * (a₁ ^ 2 * b₁) + t * (a₂ ^ 2 * b₂) = 0 at e1
  change s * (a₁ * b₁ ^ 2) + t * (a₂ * b₂ ^ 2) = 0 at e2
  change s * b₁ ^ 3 + t * b₂ ^ 3 = 0 at e3
  have hs1 : s * a₁ ^ 2 * (a₁ * b₂ - a₂ * b₁) = 0 := by
    linear_combination b₂ * e0 - a₂ * e1
  have hs2 : s * b₁ ^ 2 * (a₁ * b₂ - a₂ * b₁) = 0 := by
    linear_combination b₂ * e2 - a₂ * e3
  have hs : s = 0 := by
    by_cases ha : a₁ = 0
    · have hb : b₁ ≠ 0 := by
        rintro rfl
        apply hΔ
        rw [ha]
        ring
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hs2).resolve_right hΔ)).resolve_right
        (pow_ne_zero 2 hb)
    · exact (mul_eq_zero.1 ((mul_eq_zero.1 hs1).resolve_right hΔ)).resolve_right
        (pow_ne_zero 2 ha)
  subst hs
  refine ⟨rfl, ?_⟩
  by_contra ht
  have ha : a₂ = 0 := by
    have h0 : t * a₂ ^ 3 = 0 := by linear_combination e0
    exact (pow_eq_zero_iff three_ne_zero).1 ((mul_eq_zero.1 h0).resolve_left ht)
  have hb : b₂ = 0 := by
    have h0 : t * b₂ ^ 3 = 0 := by linear_combination e3
    exact (pow_eq_zero_iff three_ne_zero).1 ((mul_eq_zero.1 h0).resolve_left ht)
  apply hΔ
  rw [ha, hb]
  ring

/-- Two independent kernel vectors kill every `3 × 3` minor of a `3 × 4` matrix. -/
lemma det_submatrix_eq_zero_of_two_ker (M : Matrix (Fin 3) (Fin 4) 𝕜) (ν μ : Fin 4 → 𝕜)
    (hind : ∀ s t : 𝕜, s • ν + t • μ = 0 → s = 0 ∧ t = 0)
    (hν : Matrix.mulVec M ν = 0) (hμ : Matrix.mulVec M μ = 0) (k : Fin 4) :
    (M.submatrix id k.succAbove).det = 0 := by
  classical
  obtain ⟨x, hx0, hxk, hMx⟩ : ∃ x : Fin 4 → 𝕜, x ≠ 0 ∧ x k = 0 ∧ Matrix.mulVec M x = 0 := by
    by_cases h : μ k • ν - ν k • μ = 0
    · have h' := hind (μ k) (-(ν k)) (by rw [neg_smul, ← sub_eq_add_neg]; exact h)
      refine ⟨ν, fun h0 => ?_, neg_eq_zero.1 h'.2, hν⟩
      have := hind 1 0 (by rw [h0, smul_zero, zero_smul, add_zero])
      exact one_ne_zero this.1
    · refine ⟨_, h, ?_, ?_⟩
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hν, hμ, smul_zero,
          smul_zero, sub_zero]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => x (k.succAbove j), fun h0 => hx0 ?_, ?_⟩
  · funext j
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨l, rfl⟩
    · exact hxk
    · exact congrFun h0 l
  · funext i
    have := congrFun hMx i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Pi.zero_apply] at this ⊢
    rw [Fin.sum_univ_succAbove _ k, hxk, mul_zero, zero_add] at this
    exact this

/-- Scalar core of `two_lines_dichotomyK`. -/
lemma dichotomy_scalarK {A B C D E F G a₁ b₁ a₂ b₂ : 𝕜} (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (h21 : A * a₁ ^ 2 + 2 * B * a₁ * b₁ + C * b₁ ^ 2 = 0)
    (h22 : A * a₂ ^ 2 + 2 * B * a₂ * b₂ + C * b₂ ^ 2 = 0)
    (h31 : D * a₁ ^ 3 + 3 * E * a₁ ^ 2 * b₁ + 3 * F * a₁ * b₁ ^ 2 + G * b₁ ^ 3 = 0)
    (h32 : D * a₂ ^ 3 + 3 * E * a₂ ^ 2 * b₂ + 3 * F * a₂ * b₂ ^ 2 + G * b₂ ^ 3 = 0) :
    (A = 0 ∧ B = 0 ∧ C = 0) ∨
      (B ^ 2 - A * C ≠ 0 ∧ IsSquare (B ^ 2 - A * C) ∧
        ∀ k : Fin 4, ((divMatR A B C D E F G).submatrix id k.succAbove).det = 0) := by
  set Q12 := A * a₁ * a₂ + B * (a₁ * b₂ + a₂ * b₁) + C * b₁ * b₂ with hQ12
  have hid : (B ^ 2 - A * C) * (a₁ * b₂ - a₂ * b₁) ^ 2 = Q12 ^ 2 := by
    rw [hQ12]
    linear_combination (-(A * a₂ ^ 2 + 2 * B * a₂ * b₂ + C * b₂ ^ 2)) * h21
  by_cases hq : Q12 = 0
  · left
    have hΔ2 : (a₁ * b₂ - a₂ * b₁) ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
    have hA : A * (a₁ * b₂ - a₂ * b₁) ^ 2 = 0 := by
      have : A * (a₁ * b₂ - a₂ * b₁) ^ 2 = b₂ ^ 2 * (A * a₁ ^ 2 + 2 * B * a₁ * b₁ + C * b₁ ^ 2) -
          2 * b₁ * b₂ * Q12 + b₁ ^ 2 * (A * a₂ ^ 2 + 2 * B * a₂ * b₂ + C * b₂ ^ 2) := by
        rw [hQ12]; ring
      rw [this, h21, h22, hq]; ring
    have hC : C * (a₁ * b₂ - a₂ * b₁) ^ 2 = 0 := by
      have : C * (a₁ * b₂ - a₂ * b₁) ^ 2 = a₂ ^ 2 * (A * a₁ ^ 2 + 2 * B * a₁ * b₁ + C * b₁ ^ 2) -
          2 * a₁ * a₂ * Q12 + a₁ ^ 2 * (A * a₂ ^ 2 + 2 * B * a₂ * b₂ + C * b₂ ^ 2) := by
        rw [hQ12]; ring
      rw [this, h21, h22, hq]; ring
    have hB : B * (a₁ * b₂ - a₂ * b₁) ^ 2 = 0 := by
      have : B * (a₁ * b₂ - a₂ * b₁) ^ 2 =
          -(a₂ * b₂) * (A * a₁ ^ 2 + 2 * B * a₁ * b₁ + C * b₁ ^ 2) +
          (a₁ * b₂ + a₂ * b₁) * Q12 - a₁ * b₁ * (A * a₂ ^ 2 + 2 * B * a₂ * b₂ + C * b₂ ^ 2) := by
        rw [hQ12]; ring
      rw [this, h21, h22, hq]; ring
    exact ⟨(mul_eq_zero.1 hA).resolve_right hΔ2, (mul_eq_zero.1 hB).resolve_right hΔ2,
      (mul_eq_zero.1 hC).resolve_right hΔ2⟩
  · right
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      apply hq
      have h1 : Q12 ^ 2 = 0 := by rw [← hid, h0, zero_mul]
      exact (pow_eq_zero_iff two_ne_zero).1 h1
    · refine ⟨Q12 / (a₁ * b₂ - a₂ * b₁), ?_⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hΔ hΔ)]
      linear_combination hid
    · refine det_submatrix_eq_zero_of_two_ker _ (ver a₁ b₁) (ver a₂ b₂) (ver_indep hΔ) ?_ ?_
      · rw [divMatR_mulVec_ver, h21, h31]
        ext i; fin_cases i <;> simp
      · rw [divMatR_mulVec_ver, h22, h32]
        ext i; fin_cases i <;> simp

/-- Scalar core of `two_lines_dichotomy`. -/
lemma dichotomy_scalar {A B C D E F G a₁ b₁ a₂ b₂ : ℝ} (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (h21 : A * a₁ ^ 2 + 2 * B * a₁ * b₁ + C * b₁ ^ 2 = 0)
    (h22 : A * a₂ ^ 2 + 2 * B * a₂ * b₂ + C * b₂ ^ 2 = 0)
    (h31 : D * a₁ ^ 3 + 3 * E * a₁ ^ 2 * b₁ + 3 * F * a₁ * b₁ ^ 2 + G * b₁ ^ 3 = 0)
    (h32 : D * a₂ ^ 3 + 3 * E * a₂ ^ 2 * b₂ + 3 * F * a₂ * b₂ ^ 2 + G * b₂ ^ 3 = 0) :
    (A = 0 ∧ B = 0 ∧ C = 0) ∨
      (0 < B ^ 2 - A * C ∧ ∀ k : Fin 4, ((divMatR A B C D E F G).submatrix id k.succAbove).det = 0) :=
  (dichotomy_scalarK hΔ h21 h22 h31 h32).imp id fun h =>
    ⟨pos_of_ne_zero_isSquare h.1 h.2.1, h.2.2⟩

/-! ### L5 -/

/-- A line through `z` lying in `Z P` has a tangent direction with `f₂ = f₃ = 0`. -/
lemma line_dir_of_memK [CharZero 𝕜] {P : MvPolynomial (Fin 3) 𝕜} {z : Fin 3 → 𝕜}
    {L : AffineSubspace 𝕜 (Fin 3 → 𝕜)} (hL : IsLineK L) (hz : z ∈ L)
    (hs : (L : Set (Fin 3 → 𝕜)) ⊆ zeroSet P) :
    ∃ v : Fin 3 → 𝕜, v ≠ 0 ∧ (L : Set (Fin 3 → 𝕜)) = line z v ∧ D1 P z v = 0 ∧
      D2 P z v v = 0 ∧ D3 P z v v v = 0 := by
  obtain ⟨a, v, hv, hLe⟩ := IsLineK.exists_eq_line hL
  have hzl : z ∈ line a v := by rw [← hLe]; exact hz
  have hle : (L : Set (Fin 3 → 𝕜)) = line z v := by rw [hLe, line_eq_of_mem hzl]
  obtain ⟨t1, t2, t3⟩ := taylor_of_line_subset (hle ▸ hs)
  exact ⟨v, hv, hle, t1, t2, t3⟩

lemma line_dir_of_mem {P : MvPolynomial (Fin 3) ℝ} {z : Fin 3 → ℝ}
    {L : AffineSubspace ℝ (Fin 3 → ℝ)} (hL : IsLine3D L) (hz : z ∈ L)
    (hs : (L : Set (Fin 3 → ℝ)) ⊆ zeroSet P) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ (L : Set (Fin 3 → ℝ)) = line z v ∧ D1 P z v = 0 ∧
      D2 P z v v = 0 ∧ D3 P z v v v = 0 :=
  line_dir_of_memK hL hz hs

/-- **L5 (two lines), over a field.** Two distinct lines of `Z P` through a point with
`∂₀P ≠ 0` give `A = B = C = 0` there, or `N ≠ 0`, `N` a square, and all `divMinors` zero
there. -/
theorem two_lines_dichotomyK [CharZero 𝕜] {P : MvPolynomial (Fin 3) 𝕜} {z : Fin 3 → 𝕜}
    {L₁ L₂ : AffineSubspace 𝕜 (Fin 3 → 𝕜)} (_hz : z ∈ zeroSet P)
    (hx : eval z (pderiv 0 P) ≠ 0) (h₁ : IsLineK L₁) (h₂ : IsLineK L₂) (hne : L₁ ≠ L₂)
    (hz₁ : z ∈ L₁) (hz₂ : z ∈ L₂) (hs₁ : (L₁ : Set (Fin 3 → 𝕜)) ⊆ zeroSet P)
    (hs₂ : (L₂ : Set (Fin 3 → 𝕜)) ⊆ zeroSet P) :
    (∀ i, eval z (f2coef P i) = 0) ∨
      (eval z (disc2 P) ≠ 0 ∧ IsSquare (eval z (disc2 P)) ∧ ∀ k, eval z (divMinors P k) = 0) := by
  obtain ⟨v₁, hv₁, hL₁, a₁, b₁, c₁⟩ := line_dir_of_memK h₁ hz₁ hs₁
  obtain ⟨v₂, hv₂, hL₂, a₂, b₂, c₂⟩ := line_dir_of_memK h₂ hz₂ hs₂
  have hΔ : v₁ 1 * v₂ 2 - v₂ 1 * v₁ 2 ≠ 0 := by
    intro hdet
    obtain ⟨c, hc⟩ := tangent_parallel hx a₁ a₂ hv₁ (by linear_combination hdet)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hv₂ (by rw [hc, zero_smul])
    apply hne
    apply SetLike.coe_injective
    rw [hL₁, hL₂, hc, line_smul _ _ hc0]
  have e21 := f₂_tangent P z a₁
  have e22 := f₂_tangent P z a₂
  have e31 := f₃_tangent P z a₁
  have e32 := f₃_tangent P z a₂
  rw [b₁, mul_zero] at e21
  rw [b₂, mul_zero] at e22
  rw [c₁, mul_zero] at e31
  rw [c₂, mul_zero] at e32
  simp only [f₂, f₃] at e21 e22 e31 e32
  rcases dichotomy_scalarK (A := eval z (f2coef P 0)) (B := eval z (f2coef P 1))
    (C := eval z (f2coef P 2)) (D := eval z (f3coef P 0)) (E := eval z (f3coef P 1))
    (F := eval z (f3coef P 2)) (G := eval z (f3coef P 3)) hΔ (by linear_combination e21)
    (by linear_combination e22) (by linear_combination e31) (by linear_combination e32)
    with h | ⟨hN, hS, hM⟩
  · left
    intro i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · right
    refine ⟨by rw [eval_disc2]; exact hN, by rw [eval_disc2]; exact hS, fun k => ?_⟩
    rw [eval_divMinors]
    exact hM k

/-- **L5 (two lines).** Two distinct lines of `Z P` through a point with `∂₀P ≠ 0` give
`A = B = C = 0` there, or `N > 0` and all `divMinors` zero there. -/
theorem two_lines_dichotomy {P : MvPolynomial (Fin 3) ℝ} {z : Fin 3 → ℝ}
    {L₁ L₂ : AffineSubspace ℝ (Fin 3 → ℝ)} (hz : z ∈ zeroSet P)
    (hx : eval z (pderiv 0 P) ≠ 0) (h₁ : IsLine3D L₁) (h₂ : IsLine3D L₂) (hne : L₁ ≠ L₂)
    (hz₁ : z ∈ L₁) (hz₂ : z ∈ L₂) (hs₁ : (L₁ : Set (Fin 3 → ℝ)) ⊆ zeroSet P)
    (hs₂ : (L₂ : Set (Fin 3 → ℝ)) ⊆ zeroSet P) :
    (∀ i, eval z (f2coef P i) = 0) ∨
      (0 < eval z (disc2 P) ∧ ∀ k, eval z (divMinors P k) = 0) :=
  (two_lines_dichotomyK hz hx h₁ h₂ hne hz₁ hz₂ hs₁ hs₂).imp id fun h =>
    ⟨pos_of_ne_zero_isSquare h.1 h.2.1, h.2.2⟩

/-- **L5 (divisibility), over a field.** `N ≠ 0` and zero minors: every root of `f₂` is a root
of `f₃`. -/
theorem f3_root_of_minorsK [CharZero 𝕜] {P : MvPolynomial (Fin 3) 𝕜} {z : Fin 3 → 𝕜} {r : 𝕜 × 𝕜}
    (hN : eval z (disc2 P) ≠ 0) (hM : ∀ k, eval z (divMinors P k) = 0)
    (hroot : f₂ P z r = 0) : f₃ P z r = 0 := by
  rw [eval_disc2] at hN
  have hM' := fun k => (eval_divMinors P z k) ▸ hM k
  unfold f₂ at hroot
  unfold f₃
  exact f3_root_scalarK hN hM' (by linear_combination hroot)

/-- **L5 (divisibility).** `N > 0` and zero minors: every root of `f₂` is a root of `f₃`. -/
theorem f3_root_of_minors {P : MvPolynomial (Fin 3) ℝ} {z : Fin 3 → ℝ} {r : ℝ × ℝ}
    (hN : 0 < eval z (disc2 P)) (hM : ∀ k, eval z (divMinors P k) = 0)
    (hroot : f₂ P z r = 0) : f₃ P z r = 0 :=
  f3_root_of_minorsK hN.ne' hM hroot

/-- L5 in vector form: at a point with `∂₀P ≠ 0`, `N > 0` and zero minors, a tangent asymptotic
direction has `D³P(v, v, v) = 0`. -/
theorem D3_eq_zero_of_asymptoticK [CharZero 𝕜] {P : MvPolynomial (Fin 3) 𝕜} {z v : Fin 3 → 𝕜}
    (hx : eval z (pderiv 0 P) ≠ 0) (hN : eval z (disc2 P) ≠ 0)
    (hM : ∀ k, eval z (divMinors P k) = 0) (hv : D1 P z v = 0) (hvv : D2 P z v v = 0) :
    D3 P z v v v = 0 := by
  have h2 : f₂ P z (v 1, v 2) = 0 := by rw [f₂_tangent P z hv, hvv, mul_zero]
  have h3 := f3_root_of_minorsK hN hM h2
  rw [f₃_tangent P z hv] at h3
  exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 3 hx)

theorem D3_eq_zero_of_asymptotic {P : MvPolynomial (Fin 3) ℝ} {z v : Fin 3 → ℝ}
    (hx : eval z (pderiv 0 P) ≠ 0) (hN : 0 < eval z (disc2 P))
    (hM : ∀ k, eval z (divMinors P k) = 0) (hv : D1 P z v = 0) (hvv : D2 P z v v = 0) :
    D3 P z v v v = 0 :=
  D3_eq_zero_of_asymptoticK hx hN.ne' hM hv hvv

/-! ### Degree bounds -/

lemma totalDegree_tan1_le (P : MvPolynomial (Fin 3) 𝕜) (i : Fin 3) :
    (tan1 P i).totalDegree ≤ P.totalDegree := by
  fin_cases i
  · exact (totalDegree_neg _).le.trans (totalDegree_pderiv_le 1 P)
  · exact totalDegree_pderiv_le 0 P
  · show (0 : MvPolynomial (Fin 3) 𝕜).totalDegree ≤ _
    simp

lemma totalDegree_tan2_le (P : MvPolynomial (Fin 3) 𝕜) (i : Fin 3) :
    (tan2 P i).totalDegree ≤ P.totalDegree := by
  fin_cases i
  · exact (totalDegree_neg _).le.trans (totalDegree_pderiv_le 2 P)
  · show (0 : MvPolynomial (Fin 3) 𝕜).totalDegree ≤ _
    simp
  · exact totalDegree_pderiv_le 0 P

lemma totalDegree_hess2_le (P : MvPolynomial (Fin 3) 𝕜) (E F : Fin 3 → MvPolynomial (Fin 3) 𝕜)
    (hE : ∀ i, (E i).totalDegree ≤ P.totalDegree) (hF : ∀ i, (F i).totalDegree ≤ P.totalDegree) :
    (hess2 P E F).totalDegree ≤ 3 * P.totalDegree := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  have hs : (∑ j, F j * pderiv j (pderiv i P)).totalDegree ≤ 2 * P.totalDegree :=
    totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
      have := (totalDegree_pderiv_le j _).trans (totalDegree_pderiv_le i P)
      have := hF j
      omega)
  have := hE i
  omega

lemma totalDegree_hess3_le (P : MvPolynomial (Fin 3) 𝕜)
    (E F G : Fin 3 → MvPolynomial (Fin 3) 𝕜) (hE : ∀ i, (E i).totalDegree ≤ P.totalDegree)
    (hF : ∀ i, (F i).totalDegree ≤ P.totalDegree) (hG : ∀ i, (G i).totalDegree ≤ P.totalDegree) :
    (hess3 P E F G).totalDegree ≤ 4 * P.totalDegree := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  have hs : (∑ j, F j * ∑ k, G k * pderiv k (pderiv j (pderiv i P))).totalDegree ≤
      3 * P.totalDegree := by
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
    have hs' : (∑ k, G k * pderiv k (pderiv j (pderiv i P))).totalDegree ≤ 2 * P.totalDegree :=
      totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (by
        have := ((totalDegree_pderiv_le k _).trans (totalDegree_pderiv_le j _)).trans
          (totalDegree_pderiv_le i P)
        have := hG k
        omega)
    have := hF j
    omega
  have := hE i
  omega

theorem totalDegree_f2coef_le (P : MvPolynomial (Fin 3) 𝕜) (i : Fin 3) :
    (f2coef P i).totalDegree ≤ 3 * P.totalDegree := by
  fin_cases i <;>
    exact totalDegree_hess2_le P _ _ (by first | exact totalDegree_tan1_le P | exact totalDegree_tan2_le P)
      (by first | exact totalDegree_tan1_le P | exact totalDegree_tan2_le P)

theorem totalDegree_f3coef_le (P : MvPolynomial (Fin 3) 𝕜) (i : Fin 4) :
    (f3coef P i).totalDegree ≤ 4 * P.totalDegree := by
  fin_cases i <;>
    exact totalDegree_hess3_le P _ _ _
      (by first | exact totalDegree_tan1_le P | exact totalDegree_tan2_le P)
      (by first | exact totalDegree_tan1_le P | exact totalDegree_tan2_le P)
      (by first | exact totalDegree_tan1_le P | exact totalDegree_tan2_le P)

theorem totalDegree_disc2_le (P : MvPolynomial (Fin 3) 𝕜) :
    (disc2 P).totalDegree ≤ 6 * P.totalDegree := by
  have h0 := totalDegree_f2coef_le P 0
  have h1 := totalDegree_f2coef_le P 1
  have h2 := totalDegree_f2coef_le P 2
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_pow _ _).trans ?_
    omega
  · refine (totalDegree_mul _ _).trans ?_
    omega

lemma totalDegree_det3_le (M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) 𝕜)) (r : Fin 3 → ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ r i) : M.det.totalDegree ≤ r 0 + r 1 + r 2 := by
  have hterm : ∀ j₀ j₁ j₂, (M 0 j₀ * M 1 j₁ * M 2 j₂).totalDegree ≤ r 0 + r 1 + r 2 :=
    fun j₀ j₁ j₂ => (totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_mul _ _).trans (add_le_add (h 0 j₀) (h 1 j₁))) (h 2 j₂))
  have hs : ∀ a b : MvPolynomial (Fin 3) 𝕜, a.totalDegree ≤ r 0 + r 1 + r 2 →
      b.totalDegree ≤ r 0 + r 1 + r 2 → (a - b).totalDegree ≤ r 0 + r 1 + r 2 :=
    fun a b ha hb => (totalDegree_sub a b).trans (max_le ha hb)
  have ha : ∀ a b : MvPolynomial (Fin 3) 𝕜, a.totalDegree ≤ r 0 + r 1 + r 2 →
      b.totalDegree ≤ r 0 + r 1 + r 2 → (a + b).totalDegree ≤ r 0 + r 1 + r 2 :=
    fun a b ha hb => (totalDegree_add a b).trans (max_le ha hb)
  rw [Matrix.det_fin_three]
  exact hs _ _ (ha _ _ (ha _ _ (hs _ _ (hs _ _ (hterm _ _ _) (hterm _ _ _)) (hterm _ _ _))
    (hterm _ _ _)) (hterm _ _ _)) (hterm _ _ _)

lemma totalDegree_C_mul_le' (c : 𝕜) (p : MvPolynomial (Fin 3) 𝕜) :
    (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

lemma totalDegree_divMat_le (P : MvPolynomial (Fin 3) 𝕜) (i : Fin 3) (j : Fin 4) :
    (divMat P i j).totalDegree ≤ ![3 * P.totalDegree, 3 * P.totalDegree, 4 * P.totalDegree] i := by
  have hA := totalDegree_f2coef_le P 0
  have hB := (totalDegree_C_mul_le' 2 _).trans (totalDegree_f2coef_le P 1)
  have hC := totalDegree_f2coef_le P 2
  have hD := totalDegree_f3coef_le P 0
  have hE := (totalDegree_C_mul_le' 3 _).trans (totalDegree_f3coef_le P 1)
  have hF := (totalDegree_C_mul_le' 3 _).trans (totalDegree_f3coef_le P 2)
  have hG := totalDegree_f3coef_le P 3
  have h0 : (0 : MvPolynomial (Fin 3) 𝕜).totalDegree ≤ 3 * P.totalDegree := by simp
  fin_cases i <;> fin_cases j
  · exact hA
  · exact hB
  · exact hC
  · exact h0
  · exact h0
  · exact hA
  · exact hB
  · exact hC
  · exact hD
  · exact hE
  · exact hF
  · exact hG

theorem totalDegree_divMinors_le (P : MvPolynomial (Fin 3) 𝕜) (k : Fin 4) :
    (divMinors P k).totalDegree ≤ 10 * P.totalDegree := by
  have h := totalDegree_det3_le ((divMat P).submatrix id k.succAbove)
    ![3 * P.totalDegree, 3 * P.totalDegree, 4 * P.totalDegree]
    (fun i j => totalDegree_divMat_le P i (k.succAbove j))
  have h' : (divMinors P k).totalDegree ≤
      3 * P.totalDegree + 3 * P.totalDegree + 4 * P.totalDegree := h
  omega

end Erdos655.CPS
