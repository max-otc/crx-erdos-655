module

public import Erdos655.Basic

@[expose] public section

/-!
# MP-lite L1: multiplicities of `Y = X ∪ R X`

`R = reflectX`. Under general position of `X`, `Y` has at most `4` points on a line and at most
`6` points on a circle; `|X| ≤ |Y| ≤ 2 |X|`. Extracted from `lem_richplanes` (Lines3D.lean).
-/

open Finset EuclideanGeometry

namespace Erdos655.MP

open Classical in
/-- `Y = X ∪ R X` with `R = reflectX`. -/
noncomputable def symY (X : Finset ℝ²) : Finset ℝ² :=
  X ∪ X.image IndirectIsom.reflectX.apply

lemma card_le_card_symY (X : Finset ℝ²) : X.card ≤ (symY X).card := by
  classical
  unfold symY
  convert Finset.card_le_card (Finset.subset_union_left (s₂ := X.image IndirectIsom.reflectX.apply))

lemma card_symY_le (X : Finset ℝ²) : (symY X).card ≤ 2 * X.card := by
  classical
  unfold symY
  have h1 := Finset.card_union_le X (X.image IndirectIsom.reflectX.apply)
  have h2 : (X.image IndirectIsom.reflectX.apply).card ≤ X.card := Finset.card_image_le
  convert le_trans h1 (by omega : X.card + (X.image IndirectIsom.reflectX.apply).card ≤ 2 * X.card)

lemma mem_symY {X : Finset ℝ²} {p : ℝ²} :
    p ∈ symY X ↔ p ∈ X ∨ IndirectIsom.reflectX.apply p ∈ X := by
  classical
  unfold symY
  constructor
  · intro hp
    rcases Finset.mem_union.mp (by convert hp) with h | h
    · exact Or.inl h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (by rw [IndirectIsom.reflectX_apply_self]; exact hx)
  · rintro (h | h)
    · convert Finset.mem_union_left _ h
    · convert Finset.mem_union_right X (Finset.mem_image.mpr ⟨_, h, IndirectIsom.reflectX_apply_self p⟩)

/-- `reflectX` as a linear equivalence of `ℝ²`. -/
noncomputable def reflectLin : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun := IndirectIsom.reflectX.apply
  invFun := IndirectIsom.reflectX.apply
  left_inv := IndirectIsom.reflectX_apply_self
  right_inv := IndirectIsom.reflectX_apply_self
  map_add' := fun a b => by
    apply e2c_injective; simp [IndirectIsom.reflectX, IndirectIsom.apply, e2c_add]
  map_smul' := fun t a => by
    apply e2c_injective; simp [IndirectIsom.reflectX, IndirectIsom.apply, e2c_smul]

open Classical in
/-- L1 (lines): `Y` has at most `4` points on a line. -/
lemma card_symY_line_le {X : Finset ℝ²} (hNT : NonTrilinear (X : Set ℝ²))
    (L : AffineSubspace ℝ ℝ²) (hL : Module.finrank ℝ L.direction = 1) :
    ((symY X).filter fun p => p ∈ L).card ≤ 4 := by
  let L' : AffineSubspace ℝ ℝ² := L.map reflectLin.toAffineEquiv.toAffineMap
  have hL' : Module.finrank ℝ L'.direction = 1 := by
    rw [AffineSubspace.map_direction]
    have hlin : reflectLin.toAffineEquiv.toAffineMap.linear = reflectLin.toLinearMap := rfl
    rw [hlin, LinearEquiv.finrank_map_eq reflectLin L.direction, hL]
  have hsub : (symY X).filter (fun p => p ∈ L) ⊆
      (X.filter fun p => p ∈ L) ∪ ((X.filter fun x => x ∈ L').image IndirectIsom.reflectX.apply) := by
    intro p hp
    obtain ⟨hpY, hpL⟩ := Finset.mem_filter.mp hp
    rcases mem_symY.mp hpY with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hpL⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨h, ?_⟩,
        IndirectIsom.reflectX_apply_self p⟩)
      exact ⟨p, hpL, rfl⟩
  have h1 : (X.filter fun p => p ∈ L).card ≤ 2 := by
    convert card_on_line_le_two hNT L hL
  have h2 : (X.filter fun p => p ∈ L').card ≤ 2 := by
    convert card_on_line_le_two hNT L' hL'
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 + 2 := add_le_add h1 (le_trans Finset.card_image_le h2)

open Classical in
/-- L1 (circles): `Y` has at most `6` points on a circle. -/
lemma card_symY_circle_le {X : Finset ℝ²} (hNC : NoFourConcyclic (X : Set ℝ²))
    (c : ℝ²) (r : ℝ) :
    ((symY X).filter fun p => dist p c = r).card ≤ 6 := by
  let c' := IndirectIsom.reflectX.apply c
  have hsub : (symY X).filter (fun p => dist p c = r) ⊆
      (X.filter fun p => dist p c = r) ∪
        ((X.filter fun x => dist x c' = r).image IndirectIsom.reflectX.apply) := by
    intro p hp
    obtain ⟨hpY, hd⟩ := Finset.mem_filter.mp hp
    rcases mem_symY.mp hpY with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hd⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨h, ?_⟩,
        IndirectIsom.reflectX_apply_self p⟩)
      rw [IndirectIsom.reflectX_dist]; exact hd
  have h1 : (X.filter fun p => dist p c = r).card ≤ 3 := by
    convert card_on_circle_le_three hNC c r
  have h2 : (X.filter fun p => dist p c' = r).card ≤ 3 := by
    convert card_on_circle_le_three hNC c' r
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 3 + 3 := add_le_add h1 (le_trans Finset.card_image_le h2)

end Erdos655.MP
