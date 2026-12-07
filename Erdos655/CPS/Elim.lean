module

public import Erdos655.CPS.Lines

@[expose] public section

/-!
# CPS L3/L4 core: elimination of the first variable

`elim P Q ∈ 𝕜[x₁, …, xₙ]` for `P Q ∈ 𝕜[x₀, …, xₙ]`, over a field `𝕜`:
* it vanishes at `w` whenever `P` and `Q` have a common zero `(x, w)`;
* it is nonzero when `P` and `Q` are relatively prime (Gauss lemma over `Frac 𝕜[x₁, …, xₙ]`);
* its total degree is at most `(deg P + deg Q)²` (Sylvester determinant).

It is the resultant in `x₀` of `P` and `Q`, except when both have degree `0` in `x₀`; then it is a
nonzero one of the two (constant in `x₀`) polynomials.
-/

open Polynomial

namespace Erdos655.CPS

variable {𝕜 : Type*} [Field 𝕜]

/-! ### Relative primality under algebra isomorphisms -/

lemma isRelPrime_map_algEquiv {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {x y : A} (h : IsRelPrime x y) :
    IsRelPrime (e x) (e y) := by
  intro d hx hy
  have h1 : e.symm d ∣ x := by simpa using map_dvd e.symm hx
  have h2 : e.symm d ∣ y := by simpa using map_dvd e.symm hy
  simpa using (h h1 h2).map e

/-! ### Gauss lemma: relatively prime over `A` gives coprime over `Frac A` -/

section Gauss

variable {n : ℕ}

local notation "Aₙ" => MvPolynomial (Fin n) 𝕜
local notation "Kₙ" => FractionRing (MvPolynomial (Fin n) 𝕜)

/-- Clearing denominators in `Kₙ[X]`. -/
lemma exists_clear_denom (d : Kₙ[X]) : ∃ (b : Aₙ) (e : Aₙ[X]), b ≠ 0 ∧
    e.map (algebraMap Aₙ Kₙ) = C (algebraMap Aₙ Kₙ b) * d := by
  induction d using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨b₁, e₁, hb₁, h₁⟩ := hp
    obtain ⟨b₂, e₂, hb₂, h₂⟩ := hq
    refine ⟨b₁ * b₂, C b₂ * e₁ + C b₁ * e₂, mul_ne_zero hb₁ hb₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h₁, h₂, map_mul]
    ring
  | monomial k a =>
    obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Aₙ) a
    dsimp only
    refine ⟨y, Polynomial.monomial k x, nonZeroDivisors.ne_zero y.2, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, IsLocalization.mk'_spec']

theorem isCoprime_map_fraction_of_isRelPrime {F G : (MvPolynomial (Fin n) 𝕜)[X]}
    (h : IsRelPrime F G) :
    IsCoprime (F.map (algebraMap Aₙ Kₙ)) (G.map (algebraMap Aₙ Kₙ)) := by
  classical
  let _ : StrongNormalizationMonoid Aₙ := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid Aₙ := UniqueFactorizationMonoid.toNormalizedGCDMonoid Aₙ
  have hinj : Function.Injective (algebraMap Aₙ Kₙ) := IsFractionRing.injective Aₙ Kₙ
  rw [← isRelPrime_iff_isCoprime]
  intro d hdF hdG
  by_contra hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hdF hdG
    have hF : F = 0 := Polynomial.map_injective _ hinj (by rw [hdF, Polynomial.map_zero])
    have hG : G = 0 := Polynomial.map_injective _ hinj (by rw [hdG, Polynomial.map_zero])
    rw [hF, hG] at h
    exact not_isUnit_zero (h (dvd_refl 0) (dvd_refl 0))
  obtain ⟨b, e, hb, he⟩ := exists_clear_denom d
  have hφb : algebraMap Aₙ Kₙ b ≠ 0 := fun h0 => hb (hinj (by rw [h0, map_zero]))
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at he
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hφb) hd0 he.symm
  have hφc : algebraMap Aₙ Kₙ e.content ≠ 0 := fun h0 =>
    he0 ((Polynomial.content_eq_zero_iff).mp (hinj (by rw [h0, map_zero])))
  have hsplit : e.map (algebraMap Aₙ Kₙ) =
      C (algebraMap Aₙ Kₙ e.content) * e.primPart.map (algebraMap Aₙ Kₙ) := by
    conv_lhs => rw [e.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hpp : e.primPart.map (algebraMap Aₙ Kₙ) =
      C ((algebraMap Aₙ Kₙ e.content)⁻¹ * algebraMap Aₙ Kₙ b) * d := by
    rw [Polynomial.C_mul, mul_assoc, ← he, hsplit, ← mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ hφc, Polynomial.C_1, one_mul]
  have hdiv : ∀ H : Aₙ[X], d ∣ H.map (algebraMap Aₙ Kₙ) → e.primPart ∣ H := by
    intro H hH
    rw [(Polynomial.isPrimitive_primPart e).dvd_iff_fraction_map_dvd_fraction_map Kₙ, hpp]
    exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 _
      (mul_ne_zero (inv_ne_zero hφc) hφb))).mul_left_dvd.mpr hH
  have hu : IsUnit e.primPart := h (hdiv F hdF) (hdiv G hdG)
  apply hd
  have hu' : IsUnit (e.primPart.map (algebraMap Aₙ Kₙ)) :=
    hu.map (Polynomial.mapRingHom (algebraMap Aₙ Kₙ))
  have hdd : d = C ((algebraMap Aₙ Kₙ b)⁻¹ * algebraMap Aₙ Kₙ e.content) *
      e.primPart.map (algebraMap Aₙ Kₙ) := by
    rw [Polynomial.C_mul, mul_assoc, ← hsplit, he, ← mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ hφb, Polynomial.C_1, one_mul]
  rw [hdd]
  exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero hφb) hφc))).mul hu'

end Gauss

theorem resultant_ne_zero_of_isRelPrime {n : ℕ} {F G : (MvPolynomial (Fin n) 𝕜)[X]}
    (h : IsRelPrime F G) : resultant F G ≠ 0 := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) 𝕜)
      (FractionRing (MvPolynomial (Fin n) 𝕜))) :=
    IsFractionRing.injective _ _
  intro h0
  apply resultant_ne_zero _ _ (isCoprime_map_fraction_of_isRelPrime h)
  rw [Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.natDegree_map_eq_of_injective hinj, resultant_map_map, h0, map_zero]

/-! ### The eliminant -/

variable {n : ℕ}

open Classical in
/-- Elimination of the first variable: the resultant in `x₀`, or (if both polynomials have degree
`0` in `x₀`) a nonzero one of them. -/
noncomputable def elim (P Q : MvPolynomial (Fin (n + 1)) 𝕜) : MvPolynomial (Fin n) 𝕜 :=
  if (MvPolynomial.finSuccEquiv 𝕜 n P).natDegree = 0 ∧
      (MvPolynomial.finSuccEquiv 𝕜 n Q).natDegree = 0 then
    (if (MvPolynomial.finSuccEquiv 𝕜 n P).coeff 0 ≠ 0 then
      (MvPolynomial.finSuccEquiv 𝕜 n P).coeff 0 else (MvPolynomial.finSuccEquiv 𝕜 n Q).coeff 0)
  else resultant (MvPolynomial.finSuccEquiv 𝕜 n P) (MvPolynomial.finSuccEquiv 𝕜 n Q)

/-- `elim P Q` vanishes at `w` whenever `P` and `Q` have a common zero `(x, w)`. -/
theorem eval_elim_eq_zero {P Q : MvPolynomial (Fin (n + 1)) 𝕜} (x : 𝕜) (w : Fin n → 𝕜)
    (hP : MvPolynomial.eval (Fin.cons x w) P = 0) (hQ : MvPolynomial.eval (Fin.cons x w) Q = 0) :
    MvPolynomial.eval w (elim P Q) = 0 := by
  rw [MvPolynomial.eval_eq_eval_mv_eval'] at hP hQ
  unfold elim
  split_ifs with hd hc
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd.1, Polynomial.map_C, Polynomial.eval_C] at hP
    exact hP
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd.2, Polynomial.map_C, Polynomial.eval_C] at hQ
    exact hQ
  · have hmn : (MvPolynomial.finSuccEquiv 𝕜 n P).natDegree ≠ 0 ∨
        (MvPolynomial.finSuccEquiv 𝕜 n Q).natDegree ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hd hc
    obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant
      (MvPolynomial.finSuccEquiv 𝕜 n P) (MvPolynomial.finSuccEquiv 𝕜 n Q) le_rfl le_rfl hmn
    have := congrArg (fun r => Polynomial.eval x (Polynomial.map (MvPolynomial.eval w) r)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, hP, hQ, zero_mul, add_zero] at this
    exact this.symm

/-- `elim P Q ≠ 0` for relatively prime `P`, `Q`. -/
theorem elim_ne_zero {P Q : MvPolynomial (Fin (n + 1)) 𝕜} (h : IsRelPrime P Q) :
    elim P Q ≠ 0 := by
  have hFG := isRelPrime_map_algEquiv (MvPolynomial.finSuccEquiv 𝕜 n) h
  unfold elim
  split_ifs with hd hc
  · exact hc
  · push Not at hc
    have hF0 : MvPolynomial.finSuccEquiv 𝕜 n P = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd.1, hc, map_zero]
    rw [hF0] at hFG
    have hG : IsUnit (MvPolynomial.finSuccEquiv 𝕜 n Q) := isRelPrime_zero_left.mp hFG
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd.2, h0, map_zero] at hG
    exact not_isUnit_zero hG
  · exact resultant_ne_zero_of_isRelPrime hFG

lemma totalDegree_coeff_finSuccEquiv_le (P : MvPolynomial (Fin (n + 1)) 𝕜) (i : ℕ) :
    ((MvPolynomial.finSuccEquiv 𝕜 n P).coeff i).totalDegree ≤ P.totalDegree := by
  by_cases h : (MvPolynomial.finSuccEquiv 𝕜 n P).coeff i = 0
  · rw [h, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · exact le_trans (Nat.le_add_right _ _) (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P i h)

lemma totalDegree_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial (Fin n) 𝕜)) (B : ℕ) (h : ∀ i j, (M i j).totalDegree ≤ B) :
    M.det.totalDegree ≤ Fintype.card ι * B := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  have hs : ∀ (u : ℤˣ) (p : MvPolynomial (Fin n) 𝕜), (u • p).totalDegree ≤ p.totalDegree := by
    intro u p
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp [MvPolynomial.totalDegree_neg]
  refine (hs _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card ι * B := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

lemma totalDegree_sylvester_le (F G : (MvPolynomial (Fin n) 𝕜)[X]) (m k B : ℕ)
    (hF : ∀ i, (F.coeff i).totalDegree ≤ B) (hG : ∀ i, (G.coeff i).totalDegree ≤ B)
    (i j : Fin (m + k)) : (sylvester F G m k i j).totalDegree ≤ B := by
  simp only [sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    rw [Fin.addCases_left]
    split_ifs
    · exact hG _
    · rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  | right j₁ =>
    rw [Fin.addCases_right]
    split_ifs
    · exact hF _
    · rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le _

/-- `deg (elim P Q) ≤ (deg P + deg Q)²`. -/
theorem totalDegree_elim_le (P Q : MvPolynomial (Fin (n + 1)) 𝕜) :
    (elim P Q).totalDegree ≤ (P.totalDegree + Q.totalDegree) ^ 2 := by
  have hF := totalDegree_coeff_finSuccEquiv_le P
  have hG := totalDegree_coeff_finSuccEquiv_le Q
  have hsq : P.totalDegree + Q.totalDegree ≤ (P.totalDegree + Q.totalDegree) ^ 2 := by
    rw [sq]; exact Nat.le_mul_self _
  unfold elim
  split_ifs with hd hc
  · exact (hF 0).trans ((Nat.le_add_right _ _).trans hsq)
  · exact (hG 0).trans ((Nat.le_add_left _ _).trans hsq)
  · rw [resultant]
    refine (totalDegree_det_le _ (P.totalDegree + Q.totalDegree)
      (totalDegree_sylvester_le _ _ _ _ _ (fun i => (hF i).trans (Nat.le_add_right _ _))
        (fun i => (hG i).trans (Nat.le_add_left _ _)))).trans ?_
    rw [Fintype.card_fin, sq]
    refine Nat.mul_le_mul_right _ (Nat.add_le_add ?_ ?_)
    · rw [MvPolynomial.natDegree_finSuccEquiv]; exact MvPolynomial.degreeOf_le_totalDegree _ _
    · rw [MvPolynomial.natDegree_finSuccEquiv]; exact MvPolynomial.degreeOf_le_totalDegree _ _

end Erdos655.CPS
