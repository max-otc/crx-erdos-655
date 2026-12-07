module

public import Erdos655.CPS.Lines

@[expose] public section

/-!
# CPS G: glue for lines, planes and reguli in `𝕜³ = Fin 3 → 𝕜`

Over a field `𝕜` (`CharZero` for the regulus quadric); each `…K` lemma has its real form
(`IsLine3D`, `IsRegulus`) under the old name.

* `isLineK_iff`: `IsLineK L ↔ ∃ a v, v ≠ 0 ∧ L = AffineSubspace.mk' a (span {v})`.
* `isLineK_card_le_one_of_not_subset`: a line not inside an affine subspace (a plane, say)
  meets it in at most one point.
* `isLineK_card_le_two_of_regulus`: a line not inside an `IsRegulusK` set meets it in at most two
  points.
* `isRegulusK_exists_quadric`: an `IsRegulusK` set is the zero set of a nonzero polynomial of
  total degree at most `2`.
-/

open Finset

namespace Erdos655.CPS

variable {𝕜 : Type*} [Field 𝕜]

/-! ### Lines -/

lemma mem_mk'_span_singleton_iff {a v x : Fin 3 → 𝕜} :
    x ∈ AffineSubspace.mk' a (Submodule.span 𝕜 {v}) ↔ ∃ t : 𝕜, a + t • v = x := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [ht]; abel⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by abel⟩

/-- **CPS G (lines).** A line is `mk' a (span {v})` with `v ≠ 0`. -/
theorem isLineK_iff {L : AffineSubspace 𝕜 (Fin 3 → 𝕜)} :
    IsLineK L ↔ ∃ a v : Fin 3 → 𝕜, v ≠ 0 ∧ L = AffineSubspace.mk' a (Submodule.span 𝕜 {v}) := by
  unfold IsLineK
  constructor
  · intro hL
    have hne : L.direction ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hL
      exact zero_ne_one hL
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨a, ha⟩ : (L : Set (Fin 3 → 𝕜)).Nonempty := by
      rw [AffineSubspace.nonempty_iff_ne_bot]
      rintro rfl
      exact hne (by simp)
    have hdir : Submodule.span 𝕜 {v} = L.direction := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact hv
      · rw [finrank_span_singleton hv0, hL]
    exact ⟨a, v, hv0, by rw [hdir, AffineSubspace.mk'_eq ha]⟩
  · rintro ⟨a, v, hv, rfl⟩
    rw [AffineSubspace.direction_mk', finrank_span_singleton hv]

/-- A line as a parametrised set `{a + t • v}` with `v ≠ 0`. -/
theorem isLineK_exists_param {L : AffineSubspace 𝕜 (Fin 3 → 𝕜)} (hL : IsLineK L) :
    ∃ a v : Fin 3 → 𝕜, v ≠ 0 ∧ ∀ x, x ∈ L ↔ ∃ t : 𝕜, a + t • v = x := by
  obtain ⟨a, v, hv, rfl⟩ := isLineK_iff.mp hL
  exact ⟨a, v, hv, fun x => mem_mk'_span_singleton_iff⟩

/-- A line with two distinct points in an affine subspace `A` lies in `A`. -/
theorem isLineK_le_of_two_mem {L A : AffineSubspace 𝕜 (Fin 3 → 𝕜)} (hL : IsLineK L)
    {x y : Fin 3 → 𝕜} (hxy : x ≠ y) (hxL : x ∈ L) (hyL : y ∈ L) (hxA : x ∈ A) (hyA : y ∈ A) :
    L ≤ A := by
  obtain ⟨a, v, -, hmem⟩ := isLineK_exists_param hL
  intro z hz
  obtain ⟨s, rfl⟩ := (hmem x).1 hxL
  obtain ⟨t, rfl⟩ := (hmem y).1 hyL
  obtain ⟨r, rfl⟩ := (hmem z).1 hz
  have hst : t - s ≠ 0 := by
    intro h
    apply hxy
    rw [sub_eq_zero.mp h]
  have hd : (a + t • v) -ᵥ (a + s • v) ∈ A.direction :=
    AffineSubspace.vsub_mem_direction hyA hxA
  have hmemA := AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ ((r - s) / (t - s)) hd) hxA
  convert hmemA using 1
  rw [vsub_eq_sub, vadd_eq_add]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- **CPS G (line ∩ plane).** A line not contained in an affine subspace `A` (for instance an
`IsPlane3D` plane) meets it in at most one point. -/
theorem isLineK_card_le_one_of_not_subset {L A : AffineSubspace 𝕜 (Fin 3 → 𝕜)}
    (hL : IsLineK L) (hLA : ¬ (L : Set (Fin 3 → 𝕜)) ⊆ (A : Set (Fin 3 → 𝕜)))
    {S : Finset (Fin 3 → 𝕜)} (hS : ∀ p ∈ S, p ∈ L ∧ p ∈ A) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  exact hLA fun z hz =>
    isLineK_le_of_two_mem hL hxy (hS x hx).1 (hS y hy).1 (hS x hx).2 (hS y hy).2 hz

/-! ### Reguli -/

/-- A quadratic with three distinct roots is zero. -/
lemma quad_eq_zero_of_three_roots {A B C t₁ t₂ t₃ : 𝕜} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃)
    (h23 : t₂ ≠ t₃) (h₁ : A * t₁ ^ 2 + B * t₁ + C = 0) (h₂ : A * t₂ ^ 2 + B * t₂ + C = 0)
    (h₃ : A * t₃ ^ 2 + B * t₃ + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have e12 : A * (t₁ + t₂) + B = 0 := by
    have h : (t₁ - t₂) * (A * (t₁ + t₂) + B) = 0 := by linear_combination h₁ - h₂
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h12)
  have e13 : A * (t₁ + t₃) + B = 0 := by
    have h : (t₁ - t₃) * (A * (t₁ + t₃) + B) = 0 := by linear_combination h₁ - h₃
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h13)
  have hA : A = 0 := by
    have h : (t₂ - t₃) * A = 0 := by linear_combination e12 - e13
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h23)
  have hB : B = 0 := by linear_combination e12 - (t₁ + t₂) * hA
  exact ⟨hA, hB, by linear_combination h₁ - t₁ ^ 2 * hA - t₁ * hB⟩

/-- **CPS G (line ∩ regulus).** A line not contained in an `IsRegulusK` set meets it in at most two
points. -/
theorem isLineK_card_le_two_of_regulus {L : AffineSubspace 𝕜 (Fin 3 → 𝕜)}
    {R : Set (Fin 3 → 𝕜)} (hL : IsLineK L) (hR : IsRegulusK R)
    (hLR : ¬ (L : Set (Fin 3 → 𝕜)) ⊆ R) {S : Finset (Fin 3 → 𝕜)}
    (hS : ∀ p ∈ S, p ∈ L ∧ p ∈ R) : S.card ≤ 2 := by
  obtain ⟨M, rfl⟩ := hR
  obtain ⟨a, v, -, hmem⟩ := isLineK_exists_param hL
  have hpt : ∀ t : 𝕜, M.val.mulVec ![(a + t • v) 0, (a + t • v) 1, (a + t • v) 2, 1] =
      M.val.mulVec ![a 0, a 1, a 2, 1] + t • M.val.mulVec ![v 0, v 1, v 2, 0] := by
    intro t
    have hv : ![(a + t • v) 0, (a + t • v) 1, (a + t • v) 2, 1] =
        ![a 0, a 1, a 2, 1] + t • ![v 0, v 1, v 2, 0] := by
      ext i
      fin_cases i <;> simp
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul]
  set c := M.val.mulVec ![a 0, a 1, a 2, 1] with hc
  set d := M.val.mulVec ![v 0, v 1, v 2, 0] with hd
  have hf : ∀ t : 𝕜, (a + t • v) ∈ {p : Fin 3 → 𝕜 |
      let w := M.val.mulVec ![p 0, p 1, p 2, 1]
      w 0 * w 3 = w 1 * w 2} ↔
      (d 0 * d 3 - d 1 * d 2) * t ^ 2 + (c 0 * d 3 + d 0 * c 3 - c 1 * d 2 - d 1 * c 2) * t +
        (c 0 * c 3 - c 1 * c 2) = 0 := by
    intro t
    simp only [Set.mem_ofPred_eq]
    rw [hpt t]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> intro h <;> linear_combination h
  by_contra hcard
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (not_le.mp hcard)
  obtain ⟨tx, rfl⟩ := (hmem x).1 (hS x hx).1
  obtain ⟨ty, rfl⟩ := (hmem y).1 (hS y hy).1
  obtain ⟨tz, rfl⟩ := (hmem z).1 (hS z hz).1
  have hne : ∀ {r s : 𝕜}, a + r • v ≠ a + s • v → r ≠ s := fun h hrs => h (by rw [hrs])
  obtain ⟨hA, hB, hC⟩ := quad_eq_zero_of_three_roots (hne hxy) (hne hxz) (hne hyz)
    ((hf tx).1 (hS _ hx).2) ((hf ty).1 (hS _ hy).2) ((hf tz).1 (hS _ hz).2)
  apply hLR
  intro p hp
  obtain ⟨t, rfl⟩ := (hmem p).1 hp
  rw [hf t, hA, hB, hC]
  ring

/-- The affine form `p ↦ (M (p, 1)) i` as a polynomial on `𝕜³`. -/
noncomputable def regForm (M : Matrix (Fin 4) (Fin 4) 𝕜) (i : Fin 4) : MvPolynomial (Fin 3) 𝕜 :=
  MvPolynomial.C (M i 0) * MvPolynomial.X 0 + MvPolynomial.C (M i 1) * MvPolynomial.X 1 +
    MvPolynomial.C (M i 2) * MvPolynomial.X 2 + MvPolynomial.C (M i 3)

lemma eval_regForm (M : Matrix (Fin 4) (Fin 4) 𝕜) (i : Fin 4) (p : Fin 3 → 𝕜) :
    MvPolynomial.eval p (regForm M i) = M.mulVec ![p 0, p 1, p 2, 1] i := by
  simp [regForm, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma regForm_totalDegree_C_mul_X_le (c : 𝕜) (j : Fin 3) :
    (MvPolynomial.C c * MvPolynomial.X j : MvPolynomial (Fin 3) 𝕜).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_mul _ _).trans
    (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])

lemma totalDegree_regForm_le (M : Matrix (Fin 4) (Fin 4) 𝕜) (i : Fin 4) :
    (regForm M i).totalDegree ≤ 1 := by
  unfold regForm
  refine (MvPolynomial.totalDegree_add _ _).trans
    (max_le ?_ (by simp [MvPolynomial.totalDegree_C]))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (regForm_totalDegree_C_mul_X_le _ _))
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (regForm_totalDegree_C_mul_X_le _ _) (regForm_totalDegree_C_mul_X_le _ _))

/-- The quadric `v₀ v₃ - v₁ v₂` with `v = M (p, 1)`. -/
noncomputable def regQuad (M : Matrix (Fin 4) (Fin 4) 𝕜) : MvPolynomial (Fin 3) 𝕜 :=
  regForm M 0 * regForm M 3 - regForm M 1 * regForm M 2

lemma eval_regQuad (M : Matrix (Fin 4) (Fin 4) 𝕜) (p : Fin 3 → 𝕜) :
    MvPolynomial.eval p (regQuad M) =
      M.mulVec ![p 0, p 1, p 2, 1] 0 * M.mulVec ![p 0, p 1, p 2, 1] 3 -
        M.mulVec ![p 0, p 1, p 2, 1] 1 * M.mulVec ![p 0, p 1, p 2, 1] 2 := by
  simp only [regQuad, map_sub, map_mul, eval_regForm]

lemma totalDegree_regQuad_le (M : Matrix (Fin 4) (Fin 4) 𝕜) : (regQuad M).totalDegree ≤ 2 := by
  unfold regQuad
  have h0 := totalDegree_regForm_le M 0
  have h1 := totalDegree_regForm_le M 1
  have h2 := totalDegree_regForm_le M 2
  have h3 := totalDegree_regForm_le M 3
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

section CharZero

variable [CharZero 𝕜]

/-- Every `IsRegulusK` set misses some point. -/
lemma exists_not_mem_regulus (M : Matrix.GeneralLinearGroup (Fin 4) 𝕜) :
    ∃ p : Fin 3 → 𝕜, M.val.mulVec ![p 0, p 1, p 2, 1] 0 * M.val.mulVec ![p 0, p 1, p 2, 1] 3 ≠
      M.val.mulVec ![p 0, p 1, p 2, 1] 1 * M.val.mulVec ![p 0, p 1, p 2, 1] 2 := by
  set Ni : Matrix (Fin 4) (Fin 4) 𝕜 := (M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) 𝕜).val with hNi
  have hNM : Ni * M.val = 1 := by rw [hNi]; exact M.inv_mul
  have hMN : M.val * Ni = 1 := by rw [hNi]; exact M.mul_inv
  set F : MvPolynomial (Fin 4) 𝕜 :=
    MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 with hFdef
  set G : MvPolynomial (Fin 4) 𝕜 := ∑ j, MvPolynomial.C (Ni 3 j) * MvPolynomial.X j with hGdef
  have hevalF : ∀ y : Fin 4 → 𝕜, MvPolynomial.eval y F = y 0 * y 3 - y 1 * y 2 := by
    intro y; simp [hFdef]
  have hevalG : ∀ y : Fin 4 → 𝕜, MvPolynomial.eval y G = Ni.mulVec y 3 := by
    intro y; simp [hGdef, Matrix.mulVec, dotProduct]
  have hF : F ≠ 0 := by
    intro h
    have h' := congrArg (MvPolynomial.eval ![1, 0, 0, 1]) h
    rw [hevalF, map_zero] at h'
    norm_num at h'
  have hG : G ≠ 0 := by
    intro h
    have h' := congrArg (MvPolynomial.eval (M.val.mulVec (Pi.single 3 1))) h
    rw [hevalG, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, map_zero] at h'
    simp at h'
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → 𝕜, MvPolynomial.eval y (F * G) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact mul_ne_zero hF hG (MvPolynomial.funext fun y => by rw [h y, map_zero])
  rw [map_mul, mul_ne_zero_iff, hevalF, hevalG] at hy
  obtain ⟨hyF, hyG⟩ := hy
  have hx3 : Ni.mulVec y 3 ≠ 0 := hyG
  refine ⟨![Ni.mulVec y 0 / Ni.mulVec y 3, Ni.mulVec y 1 / Ni.mulVec y 3,
    Ni.mulVec y 2 / Ni.mulVec y 3], ?_⟩
  have hvec : ![(![Ni.mulVec y 0 / Ni.mulVec y 3, Ni.mulVec y 1 / Ni.mulVec y 3,
      Ni.mulVec y 2 / Ni.mulVec y 3] : Fin 3 → 𝕜) 0,
      (![Ni.mulVec y 0 / Ni.mulVec y 3, Ni.mulVec y 1 / Ni.mulVec y 3,
      Ni.mulVec y 2 / Ni.mulVec y 3] : Fin 3 → 𝕜) 1,
      (![Ni.mulVec y 0 / Ni.mulVec y 3, Ni.mulVec y 1 / Ni.mulVec y 3,
      Ni.mulVec y 2 / Ni.mulVec y 3] : Fin 3 → 𝕜) 2, 1] =
      (Ni.mulVec y 3)⁻¹ • Ni.mulVec y := by
    ext i
    fin_cases i <;> simp [div_eq_inv_mul, hx3]
  have hv : M.val.mulVec ![(![Ni.mulVec y 0 / Ni.mulVec y 3, Ni.mulVec y 1 / Ni.mulVec y 3,
      Ni.mulVec y 2 / Ni.mulVec y 3] : Fin 3 → 𝕜) 0,
      (![Ni.mulVec y 0 / Ni.mulVec y 3, Ni.mulVec y 1 / Ni.mulVec y 3,
      Ni.mulVec y 2 / Ni.mulVec y 3] : Fin 3 → 𝕜) 1,
      (![Ni.mulVec y 0 / Ni.mulVec y 3, Ni.mulVec y 1 / Ni.mulVec y 3,
      Ni.mulVec y 2 / Ni.mulVec y 3] : Fin 3 → 𝕜) 2, 1] = (Ni.mulVec y 3)⁻¹ • y := by
    rw [hvec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  rw [hv]
  simp only [Pi.smul_apply, smul_eq_mul]
  intro h
  apply hyF
  have hinv : ((Ni.mulVec y 3)⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hx3)
  have h2 : ((Ni.mulVec y 3)⁻¹) ^ 2 * (y 0 * y 3 - y 1 * y 2) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left hinv

/-- **CPS G (regulus = quadric).** An `IsRegulusK` set is the zero set of a nonzero polynomial of
total degree at most `2`. -/
theorem isRegulusK_exists_quadric {R : Set (Fin 3 → 𝕜)} (hR : IsRegulusK R) :
    ∃ q : MvPolynomial (Fin 3) 𝕜, q.totalDegree ≤ 2 ∧ q ≠ 0 ∧
      R = {p | MvPolynomial.eval p q = 0} := by
  obtain ⟨M, rfl⟩ := hR
  refine ⟨regQuad M.val, totalDegree_regQuad_le _, ?_, ?_⟩
  · intro hq
    obtain ⟨p, hp⟩ := exists_not_mem_regulus M
    apply hp
    have h := congrArg (MvPolynomial.eval p) hq
    rw [eval_regQuad, map_zero] at h
    exact sub_eq_zero.mp h
  · ext p
    simp only [Set.mem_ofPred_eq, eval_regQuad, sub_eq_zero]

end CharZero

/-! ### Real forms -/

theorem isLine3D_iff {L : AffineSubspace ℝ (Fin 3 → ℝ)} :
    IsLine3D L ↔ ∃ a v : Fin 3 → ℝ, v ≠ 0 ∧ L = AffineSubspace.mk' a (Submodule.span ℝ {v}) :=
  isLineK_iff

theorem isLine3D_exists_param {L : AffineSubspace ℝ (Fin 3 → ℝ)} (hL : IsLine3D L) :
    ∃ a v : Fin 3 → ℝ, v ≠ 0 ∧ ∀ x, x ∈ L ↔ ∃ t : ℝ, a + t • v = x :=
  isLineK_exists_param hL

theorem isLine3D_le_of_two_mem {L A : AffineSubspace ℝ (Fin 3 → ℝ)} (hL : IsLine3D L)
    {x y : Fin 3 → ℝ} (hxy : x ≠ y) (hxL : x ∈ L) (hyL : y ∈ L) (hxA : x ∈ A) (hyA : y ∈ A) :
    L ≤ A :=
  isLineK_le_of_two_mem hL hxy hxL hyL hxA hyA

theorem isLine3D_card_le_one_of_not_subset {L A : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hL : IsLine3D L) (hLA : ¬ (L : Set (Fin 3 → ℝ)) ⊆ (A : Set (Fin 3 → ℝ)))
    {S : Finset (Fin 3 → ℝ)} (hS : ∀ p ∈ S, p ∈ L ∧ p ∈ A) : S.card ≤ 1 :=
  isLineK_card_le_one_of_not_subset hL hLA hS

theorem isLine3D_card_le_two_of_regulus {L : AffineSubspace ℝ (Fin 3 → ℝ)}
    {R : Set (Fin 3 → ℝ)} (hL : IsLine3D L) (hR : IsRegulus R)
    (hLR : ¬ (L : Set (Fin 3 → ℝ)) ⊆ R) {S : Finset (Fin 3 → ℝ)}
    (hS : ∀ p ∈ S, p ∈ L ∧ p ∈ R) : S.card ≤ 2 :=
  isLineK_card_le_two_of_regulus hL hR hLR hS

theorem isRegulus_exists_quadric {R : Set (Fin 3 → ℝ)} (hR : IsRegulus R) :
    ∃ q : MvPolynomial (Fin 3) ℝ, q.totalDegree ≤ 2 ∧ q ≠ 0 ∧
      R = {p | MvPolynomial.eval p q = 0} :=
  isRegulusK_exists_quadric hR

end Erdos655.CPS
