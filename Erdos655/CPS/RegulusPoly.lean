module

public import Erdos655.CPS.Lines

@[expose] public section

/-!
# CPS G: a regulus is the zero set of a nonzero quadric

Over a field `𝕜` of characteristic zero. `IsRegulusK R` (Lines.lean) gives `M ∈ GL(4, 𝕜)` with `R = {p | v₀ v₃ = v₁ v₂, v = M (p, 1)}`.
The polynomial `q(p) = v₀ v₃ − v₁ v₂` has total degree `≤ 2` and `R = Z q`. It is nonzero: a
nondegenerate form does not vanish on the affine hyperplane `M({x₃ = 1})`, which misses `0`
(CPS-REFEREE §2, §4).
-/

open Matrix

namespace Erdos655.CPS

variable {𝕜 : Type*} [Field 𝕜]

/-- The affine form `p ↦ (M (p, 1)) k` as a polynomial. -/
noncomputable def affForm (M : Matrix (Fin 4) (Fin 4) 𝕜) (k : Fin 4) : MvPolynomial (Fin 3) 𝕜 :=
  MvPolynomial.C (M k 0) * MvPolynomial.X 0 + MvPolynomial.C (M k 1) * MvPolynomial.X 1 +
    MvPolynomial.C (M k 2) * MvPolynomial.X 2 + MvPolynomial.C (M k 3)

/-- The quadric `v₀ v₃ − v₁ v₂`, `v = M (p, 1)`. -/
noncomputable def regulusPoly (M : Matrix (Fin 4) (Fin 4) 𝕜) : MvPolynomial (Fin 3) 𝕜 :=
  affForm M 0 * affForm M 3 - affForm M 1 * affForm M 2

lemma eval_affForm (M : Matrix (Fin 4) (Fin 4) 𝕜) (k : Fin 4) (p : Fin 3 → 𝕜) :
    MvPolynomial.eval p (affForm M k) = (M *ᵥ ![p 0, p 1, p 2, 1]) k := by
  simp [affForm, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma eval_regulusPoly (M : Matrix (Fin 4) (Fin 4) 𝕜) (p : Fin 3 → 𝕜) :
    MvPolynomial.eval p (regulusPoly M) =
      (M *ᵥ ![p 0, p 1, p 2, 1]) 0 * (M *ᵥ ![p 0, p 1, p 2, 1]) 3 -
        (M *ᵥ ![p 0, p 1, p 2, 1]) 1 * (M *ᵥ ![p 0, p 1, p 2, 1]) 2 := by
  simp only [regulusPoly, map_sub, map_mul, eval_affForm]

lemma totalDegree_affForm_le (M : Matrix (Fin 4) (Fin 4) 𝕜) (k : Fin 4) :
    (affForm M k).totalDegree ≤ 1 := by
  have hCX : ∀ (c : 𝕜) (j : Fin 3),
      (MvPolynomial.C c * MvPolynomial.X j : MvPolynomial (Fin 3) 𝕜).totalDegree ≤ 1 := by
    intro c j
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  unfold affForm
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by
    rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hCX _ _))
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hCX _ _) (hCX _ _))

lemma totalDegree_regulusPoly_le (M : Matrix (Fin 4) (Fin 4) 𝕜) :
    (regulusPoly M).totalDegree ≤ 2 := by
  unfold regulusPoly
  have h := totalDegree_affForm_le M
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := h 0; have := h 3; omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := h 1; have := h 2; omega

section CharZero

variable [CharZero 𝕜]

/-- The quadric of an invertible matrix is a nonzero polynomial. -/
lemma regulusPoly_ne_zero (M : Matrix.GeneralLinearGroup (Fin 4) 𝕜) :
    regulusPoly M.val ≠ 0 := by
  intro h0
  have hMinv : (M⁻¹).val * M.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hMinv' : M.val * (M⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  -- if `((M⁻¹) c) 3 ≠ 0` then `c` lies on the cone `c₀ c₃ = c₁ c₂`
  have key : ∀ c : Fin 4 → 𝕜, ((M⁻¹).val *ᵥ c) 3 ≠ 0 → c 0 * c 3 - c 1 * c 2 = 0 := by
    intro c hl
    obtain ⟨y, hy⟩ : ∃ y, y = (M⁻¹).val *ᵥ c := ⟨_, rfl⟩
    rw [← hy] at hl
    have hMy : M.val *ᵥ y = c := by
      rw [hy, Matrix.mulVec_mulVec, hMinv', Matrix.one_mulVec]
    set p : Fin 3 → 𝕜 := ![y 0 / y 3, y 1 / y 3, y 2 / y 3] with hp
    have hvec : ![p 0, p 1, p 2, 1] = (y 3)⁻¹ • y := by
      ext k
      fin_cases k <;> simp [hp, div_eq_inv_mul, inv_mul_cancel₀ hl]
    have hMp : M.val *ᵥ ![p 0, p 1, p 2, 1] = (y 3)⁻¹ • c := by
      rw [hvec, Matrix.mulVec_smul, hMy]
    have := congrArg (MvPolynomial.eval p) h0
    rw [eval_regulusPoly, map_zero, hMp] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have hl2 : (y 3)⁻¹ * (y 3)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hl) (inv_ne_zero hl)
    have h2 : ((y 3)⁻¹ * (y 3)⁻¹) * (c 0 * c 3 - c 1 * c 2) = 0 := by
      linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left hl2
  obtain ⟨m, hm⟩ : ∃ m : Fin 4 → 𝕜, ∀ c : Fin 4 → 𝕜, ((M⁻¹).val *ᵥ c) 3 = ∑ j, m j * c j :=
    ⟨fun j => (M⁻¹).val 3 j, fun c => by simp [Matrix.mulVec, dotProduct]⟩
  have key' : ∀ c : Fin 4 → 𝕜, c 0 * c 3 - c 1 * c 2 ≠ 0 → ∑ j, m j * c j = 0 := by
    intro c hc
    rw [← hm]
    by_contra h
    exact hc (key c h)
  have c1 : m 0 * 1 + m 1 * 0 + m 2 * 0 + m 3 * 1 = 0 := by
    have h := key' ![1, 0, 0, 1] (by show (1 : 𝕜) * 1 - 0 * 0 ≠ 0; norm_num)
    rwa [Fin.sum_univ_four] at h
  have c2 : m 0 * 1 + m 1 * 0 + m 2 * 0 + m 3 * 2 = 0 := by
    have h := key' ![1, 0, 0, 2] (by show (1 : 𝕜) * 2 - 0 * 0 ≠ 0; norm_num)
    rwa [Fin.sum_univ_four] at h
  have c3 : m 0 * 0 + m 1 * 1 + m 2 * (-1) + m 3 * 0 = 0 := by
    have h := key' ![0, 1, -1, 0] (by show (0 : 𝕜) * 0 - 1 * (-1) ≠ 0; norm_num)
    rwa [Fin.sum_univ_four] at h
  have c4 : m 0 * 0 + m 1 * 1 + m 2 * (-2) + m 3 * 0 = 0 := by
    have h := key' ![0, 1, -2, 0] (by show (0 : 𝕜) * 0 - 1 * (-2) ≠ 0; norm_num)
    rwa [Fin.sum_univ_four] at h
  have z0 : m 0 = 0 := by linear_combination 2 * c1 - c2
  have z1 : m 1 = 0 := by linear_combination 2 * c3 - c4
  have z2 : m 2 = 0 := by linear_combination c3 - c4
  have z3 : m 3 = 0 := by linear_combination c2 - c1
  have h1 := hm (M.val *ᵥ Pi.single 3 1)
  rw [Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec] at h1
  simp [Fin.sum_univ_four, z0, z1, z2, z3] at h1

/-- G: a regulus is the zero set of a nonzero polynomial of degree `≤ 2`. -/
theorem IsRegulusK.exists_poly {R : Set (Fin 3 → 𝕜)} (hR : IsRegulusK R) :
    ∃ q : MvPolynomial (Fin 3) 𝕜, q ≠ 0 ∧ q.totalDegree ≤ 2 ∧ R = zeroSet q := by
  obtain ⟨M, rfl⟩ := hR
  refine ⟨regulusPoly M.val, regulusPoly_ne_zero M, totalDegree_regulusPoly_le _, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, mem_zeroSet, eval_regulusPoly, sub_eq_zero]

end CharZero

/-- G over `ℝ`: a regulus is the zero set of a nonzero polynomial of degree `≤ 2`. -/
theorem IsRegulus.exists_poly {R : Set (Fin 3 → ℝ)} (hR : IsRegulus R) :
    ∃ q : MvPolynomial (Fin 3) ℝ, q ≠ 0 ∧ q.totalDegree ≤ 2 ∧ R = zeroSet q :=
  IsRegulusK.exists_poly hR

end Erdos655.CPS
