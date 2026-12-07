module

public import Erdos655.CPS.Lines

@[expose] public section

/-!
# CPS L8: three pairwise skew lines lie on a regulus (existence)

Over a field `𝕜`. Homogenise: the line `a + t • v` spans the plane `W = span {(a, 1), (v, 0)}` of
`𝕜⁴`. For pairwise skew lines `W₀ ⊕ W₁ = 𝕜⁴` and `W₂` is the graph of an isomorphism `W₀ → W₁`. In the basis
`(f₁, f₂, T f₁, T f₂)` the three planes are `{c₂ = c₃ = 0}`, `{c₀ = c₁ = 0}` and `{(1, t, 1, t)}`,
all on `c₀ c₃ = c₁ c₂`, which is the `IsRegulus` normal form (Basic.lean:341).
-/

open Matrix

namespace Erdos655.CPS

variable {𝕜 : Type*} [Field 𝕜]

/-- Homogeneous point `(a, 1)`. -/
def homPt (a : Fin 3 → 𝕜) : Fin 4 → 𝕜 := ![a 0, a 1, a 2, 1]

/-- Homogeneous direction `(v, 0)`. -/
def homDir (v : Fin 3 → 𝕜) : Fin 4 → 𝕜 := ![v 0, v 1, v 2, 0]

lemma hom_line (a v : Fin 3 → 𝕜) (t : 𝕜) :
    ![(a + t • v) 0, (a + t • v) 1, (a + t • v) 2, 1] = homPt a + t • homDir v := by
  ext i
  fin_cases i <;> simp [homPt, homDir]

/-- Two parametrised lines are skew: disjoint and not parallel. -/
def SkewParam (a v a' v' : Fin 3 → 𝕜) : Prop :=
  (∀ s t : 𝕜, a + s • v ≠ a' + t • v') ∧ ∀ c : 𝕜, v ≠ c • v'

lemma skew_indep {a v a' v' : Fin 3 → 𝕜} (hv' : v' ≠ 0) (h : SkewParam a v a' v')
    {x y x' y' : 𝕜}
    (hsum : x • homPt a + y • homDir v + x' • homPt a' + y' • homDir v' = 0) :
    x = 0 ∧ y = 0 ∧ x' = 0 ∧ y' = 0 := by
  have hc : ∀ i : Fin 3, x * a i + y * v i + x' * a' i + y' * v' i = 0 := by
    intro i
    fin_cases i
    · simpa [homPt, homDir] using congrFun hsum 0
    · simpa [homPt, homDir] using congrFun hsum 1
    · simpa [homPt, homDir] using congrFun hsum 2
  have h3 : x + x' = 0 := by
    have := congrFun hsum 3
    simpa [homPt, homDir] using this
  have hx : x = 0 := by
    by_contra hx
    apply h.1 (y / x) (-y' / x)
    ext i
    have hi := hc i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_div' _ _ _ hx, add_div' _ _ _ hx,
      div_left_inj' hx]
    linear_combination hi - a' i * h3
  have hx' : x' = 0 := by linear_combination h3 - hx
  have hy : y = 0 := by
    by_contra hy
    apply h.2 (-y' / y)
    ext i
    have hi := hc i
    rw [hx, hx'] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hy]
    linear_combination hi
  refine ⟨hx, hy, hx', ?_⟩
  by_contra hy'
  apply hv'
  ext i
  have hi := hc i
  rw [hx, hx', hy] at hi
  simp only [zero_mul, add_zero, zero_add] at hi
  exact (mul_eq_zero.mp hi).resolve_left hy'

lemma exists_ker_2x2 {p q r s : 𝕜} (h : p * s - q * r = 0) :
    ∃ x y : 𝕜, (x ≠ 0 ∨ y ≠ 0) ∧ x * p + y * r = 0 ∧ x * q + y * s = 0 := by
  by_cases h1 : r ≠ 0 ∨ p ≠ 0
  · exact ⟨r, -p, by simpa using h1, by ring, by linear_combination -h⟩
  · push Not at h1
    by_cases h2 : s ≠ 0 ∨ q ≠ 0
    · exact ⟨s, -q, by simpa using h2, by linear_combination h, by ring⟩
    · push Not at h2
      exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1.2], by simp [h2.2]⟩

lemma solve_2x2 {p q r s u w : 𝕜} (hΔ : p * s - q * r ≠ 0) (h1 : p * u + r * w = 0)
    (h2 : q * u + s * w = 0) : u = 0 ∧ w = 0 := by
  constructor
  · have : u * (p * s - q * r) = 0 := by linear_combination s * h1 - r * h2
    exact (mul_eq_zero.mp this).resolve_right hΔ
  · have : w * (p * s - q * r) = 0 := by linear_combination p * h2 - q * h1
    exact (mul_eq_zero.mp this).resolve_right hΔ

/-- The matrix with columns `c₀, c₁, c₂, c₃`. -/
def colMat (c : Fin 4 → Fin 4 → 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 := Matrix.of fun r k => c k r

lemma colMat_mulVec (c : Fin 4 → Fin 4 → 𝕜) (w : Fin 4 → 𝕜) :
    colMat c *ᵥ w = w 0 • c 0 + w 1 • c 1 + w 2 • c 2 + w 3 • c 3 := by
  ext r
  simp [colMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma det_ne_zero_of_ker {B : Matrix (Fin 4) (Fin 4) 𝕜} (h : ∀ w, B *ᵥ w = 0 → w = 0) :
    B.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hBw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact hw (h w hBw)

lemma mulVec_inj_of_det {B : Matrix (Fin 4) (Fin 4) 𝕜} (hB : B.det ≠ 0) {w w' : Fin 4 → 𝕜}
    (h : B *ᵥ w = B *ᵥ w') : w = w' := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have := congrArg (fun z => B⁻¹ *ᵥ z) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using this

/-- L8 (parametrised): three pairwise skew lines lie on a regulus. -/
theorem regulus_of_three_skew_paramK (a v : Fin 3 → Fin 3 → 𝕜) (hv : ∀ i, v i ≠ 0)
    (hskew : ∀ i j, i ≠ j → SkewParam (a i) (v i) (a j) (v j)) :
    ∃ R, IsRegulusK R ∧ ∀ i, line (a i) (v i) ⊆ R := by
  -- `N` has columns `(a₀,1), (v₀,0), (a₁,1), (v₁,0)`.
  obtain ⟨N, hNw⟩ : ∃ N : Matrix (Fin 4) (Fin 4) 𝕜, ∀ w, N *ᵥ w =
      w 0 • homPt (a 0) + w 1 • homDir (v 0) + w 2 • homPt (a 1) + w 3 • homDir (v 1) :=
    ⟨colMat ![homPt (a 0), homDir (v 0), homPt (a 1), homDir (v 1)], fun w => by
      rw [colMat_mulVec]; simp⟩
  have hNdet : N.det ≠ 0 := det_ne_zero_of_ker fun w hw => by
    rw [hNw] at hw
    obtain ⟨h0, h1, h2, h3⟩ := skew_indep (hv 1) (hskew 0 1 (by decide)) hw
    ext k; fin_cases k <;> simp [h0, h1, h2, h3]
  have hNu : IsUnit N.det := isUnit_iff_ne_zero.mpr hNdet
  obtain ⟨c, hNc⟩ : ∃ c, N *ᵥ c = homPt (a 2) := ⟨N⁻¹ *ᵥ homPt (a 2), by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hNu, Matrix.one_mulVec]⟩
  obtain ⟨d, hNd⟩ : ∃ d, N *ᵥ d = homDir (v 2) := ⟨N⁻¹ *ᵥ homDir (v 2), by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hNu, Matrix.one_mulVec]⟩
  have hc := hNc
  have hd := hNd
  rw [hNw] at hc hd
  -- the two diagonal blocks are invertible
  have hΔ₂ : c 2 * d 3 - c 3 * d 2 ≠ 0 := by
    intro h0
    obtain ⟨x, y, hxy, e1, e2⟩ := exists_ker_2x2 h0
    have hsum : x • homPt (a 2) + y • homDir (v 2) + (-(x * c 0 + y * d 0)) • homPt (a 0) +
        (-(x * c 1 + y * d 1)) • homDir (v 0) = 0 := by
      rw [← hc, ← hd]
      ext k
      have ek := congrArg (fun z : Fin 4 → 𝕜 => z k) (show (x * c 2 + y * d 2) • homPt (a 1) +
        (x * c 3 + y * d 3) • homDir (v 1) = 0 by rw [e1, e2]; simp)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ek ⊢
      linear_combination ek
    obtain ⟨hx, hy, -, -⟩ := skew_indep (hv 0) (hskew 2 0 (by decide)) hsum
    rcases hxy with h | h <;> contradiction
  have hΔ₁ : c 0 * d 1 - c 1 * d 0 ≠ 0 := by
    intro h0
    obtain ⟨x, y, hxy, e1, e2⟩ := exists_ker_2x2 h0
    have hsum : x • homPt (a 2) + y • homDir (v 2) + (-(x * c 2 + y * d 2)) • homPt (a 1) +
        (-(x * c 3 + y * d 3)) • homDir (v 1) = 0 := by
      rw [← hc, ← hd]
      ext k
      have ek := congrArg (fun z : Fin 4 → 𝕜 => z k) (show (x * c 0 + y * d 0) • homPt (a 0) +
        (x * c 1 + y * d 1) • homDir (v 0) = 0 by rw [e1, e2]; simp)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ek ⊢
      linear_combination ek
    obtain ⟨hx, hy, -, -⟩ := skew_indep (hv 1) (hskew 2 1 (by decide)) hsum
    rcases hxy with h | h <;> contradiction
  -- `K` is block diagonal; `B = N K` has columns `f₁, f₂, T f₁, T f₂`.
  obtain ⟨K, hK0, hK1, hK2, hK3⟩ : ∃ K : Matrix (Fin 4) (Fin 4) 𝕜,
      (∀ u : Fin 4 → 𝕜, (K *ᵥ u) 0 = c 0 * u 0 + d 0 * u 1) ∧
      (∀ u : Fin 4 → 𝕜, (K *ᵥ u) 1 = c 1 * u 0 + d 1 * u 1) ∧
      (∀ u : Fin 4 → 𝕜, (K *ᵥ u) 2 = c 2 * u 2 + d 2 * u 3) ∧
      (∀ u : Fin 4 → 𝕜, (K *ᵥ u) 3 = c 3 * u 2 + d 3 * u 3) :=
    ⟨!![c 0, d 0, 0, 0; c 1, d 1, 0, 0; 0, 0, c 2, d 2; 0, 0, c 3, d 3],
      fun u => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four],
      fun u => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four],
      fun u => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four],
      fun u => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]⟩
  have hBdet : (N * K).det ≠ 0 := det_ne_zero_of_ker fun u hu => by
    rw [← Matrix.mulVec_mulVec] at hu
    have hKu0 : K *ᵥ u = 0 := mulVec_inj_of_det hNdet (by rw [hu, Matrix.mulVec_zero])
    have e0 : c 0 * u 0 + d 0 * u 1 = 0 := by rw [← hK0, hKu0, Pi.zero_apply]
    have e1 : c 1 * u 0 + d 1 * u 1 = 0 := by rw [← hK1, hKu0, Pi.zero_apply]
    have e2 : c 2 * u 2 + d 2 * u 3 = 0 := by rw [← hK2, hKu0, Pi.zero_apply]
    have e3 : c 3 * u 2 + d 3 * u 3 = 0 := by rw [← hK3, hKu0, Pi.zero_apply]
    obtain ⟨u0, u1⟩ := solve_2x2 hΔ₁ e0 e1
    obtain ⟨u2, u3⟩ := solve_2x2 hΔ₂ e2 e3
    ext k; fin_cases k <;> simp [u0, u1, u2, u3]
  have hBu : IsUnit (N * K).det := isUnit_iff_ne_zero.mpr hBdet
  let M : Matrix.GeneralLinearGroup (Fin 4) 𝕜 :=
    ⟨(N * K)⁻¹, N * K, Matrix.nonsing_inv_mul _ hBu, Matrix.mul_nonsing_inv _ hBu⟩
  refine ⟨{p : Fin 3 → 𝕜 | let w := M.val.mulVec ![p 0, p 1, p 2, 1]; w 0 * w 3 = w 1 * w 2},
    ⟨M, rfl⟩, ?_⟩
  intro i p hp
  obtain ⟨t, rfl⟩ := hp
  show ((N * K)⁻¹ *ᵥ ![(a i + t • v i) 0, (a i + t • v i) 1, (a i + t • v i) 2, 1]) 0 *
      ((N * K)⁻¹ *ᵥ ![(a i + t • v i) 0, (a i + t • v i) 1, (a i + t • v i) 2, 1]) 3 =
    ((N * K)⁻¹ *ᵥ ![(a i + t • v i) 0, (a i + t • v i) 1, (a i + t • v i) 2, 1]) 1 *
      ((N * K)⁻¹ *ᵥ ![(a i + t • v i) 0, (a i + t • v i) 1, (a i + t • v i) 2, 1]) 2
  rw [hom_line]
  obtain ⟨u, hu⟩ : ∃ u, u = (N * K)⁻¹ *ᵥ (homPt (a i) + t • homDir (v i)) := ⟨_, rfl⟩
  rw [← hu]
  have hX : N *ᵥ (K *ᵥ u) = homPt (a i) + t • homDir (v i) := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBu,
      Matrix.one_mulVec]
  fin_cases i
  · -- line 0: `K u = (1, t, 0, 0)`
    have h := mulVec_inj_of_det hNdet (hX.trans (show homPt (a 0) + t • homDir (v 0) =
      N *ᵥ ![1, t, 0, 0] by rw [hNw]; simp))
    have e2 : c 2 * u 2 + d 2 * u 3 = 0 := by rw [← hK2, h]; simp
    have e3 : c 3 * u 2 + d 3 * u 3 = 0 := by rw [← hK3, h]; simp
    obtain ⟨u2, u3⟩ := solve_2x2 hΔ₂ e2 e3
    simp [u2, u3]
  · -- line 1: `K u = (0, 0, 1, t)`
    have h := mulVec_inj_of_det hNdet (hX.trans (show homPt (a 1) + t • homDir (v 1) =
      N *ᵥ ![0, 0, 1, t] by rw [hNw]; simp))
    have e0 : c 0 * u 0 + d 0 * u 1 = 0 := by rw [← hK0, h]; simp
    have e1 : c 1 * u 0 + d 1 * u 1 = 0 := by rw [← hK1, h]; simp
    obtain ⟨u0, u1⟩ := solve_2x2 hΔ₁ e0 e1
    simp [u0, u1]
  · -- line 2: `u = (1, t, 1, t)`
    have hKe : K *ᵥ ![1, t, 1, t] = c + t • d := by
      ext k
      fin_cases k <;> simp [hK0, hK1, hK2, hK3] <;> ring
    have h3 : (N * K) *ᵥ u = (N * K) *ᵥ ![1, t, 1, t] := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, hKe, Matrix.mulVec_add,
        Matrix.mulVec_smul, hNc, hNd]
      all_goals rfl
    rw [mulVec_inj_of_det hBdet h3]
    simp

/-- L8 (blueprint form, existence only): three pairwise skew lines lie on a
regulus. -/
theorem regulus_of_three_skewK (m : Fin 3 → AffineSubspace 𝕜 (Fin 3 → 𝕜))
    (hm : ∀ i, IsLineK (m i))
    (hskew : Pairwise fun i j => Disjoint (m i : Set (Fin 3 → 𝕜)) (m j) ∧
      (m i).direction ≠ (m j).direction) :
    ∃ R, IsRegulusK R ∧ ∀ i, (m i : Set (Fin 3 → 𝕜)) ⊆ R := by
  choose a v hv hmv using fun i => IsLineK.exists_eq_line (hm i)
  have hmeq : ∀ i, m i = lineAS (a i) (v i) := fun i =>
    SetLike.coe_injective (by rw [coe_lineAS, hmv i])
  obtain ⟨R, hR, hsub⟩ := regulus_of_three_skew_paramK a v hv fun i j hij => by
    refine ⟨fun s t hst => ?_, fun c hc => ?_⟩
    · have hi : a i + s • v i ∈ (m i : Set (Fin 3 → 𝕜)) := by rw [hmv i]; exact ⟨s, rfl⟩
      have hj : a i + s • v i ∈ (m j : Set (Fin 3 → 𝕜)) := by rw [hmv j, hst]; exact ⟨t, rfl⟩
      exact Set.disjoint_left.mp (hskew hij).1 hi hj
    · have hc0 : c ≠ 0 := by
        rintro rfl
        exact hv i (by rw [hc, zero_smul])
      apply (hskew hij).2
      rw [hmeq i, hmeq j, lineAS, lineAS, AffineSubspace.direction_mk',
        AffineSubspace.direction_mk', hc]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0) _
  exact ⟨R, hR, fun i => by rw [hmv i]; exact hsub i⟩

/-- L8 (parametrised) over `ℝ`. -/
theorem regulus_of_three_skew_param (a v : Fin 3 → Fin 3 → ℝ) (hv : ∀ i, v i ≠ 0)
    (hskew : ∀ i j, i ≠ j → SkewParam (a i) (v i) (a j) (v j)) :
    ∃ R, IsRegulus R ∧ ∀ i, line (a i) (v i) ⊆ R :=
  regulus_of_three_skew_paramK a v hv hskew

/-- L8 over `ℝ`. -/
theorem regulus_of_three_skew (m : Fin 3 → AffineSubspace ℝ (Fin 3 → ℝ))
    (hm : ∀ i, IsLine3D (m i))
    (hskew : Pairwise fun i j => Disjoint (m i : Set (Fin 3 → ℝ)) (m j) ∧
      (m i).direction ≠ (m j).direction) :
    ∃ R, IsRegulus R ∧ ∀ i, (m i : Set (Fin 3 → ℝ)) ⊆ R :=
  regulus_of_three_skewK m hm hskew

end Erdos655.CPS
