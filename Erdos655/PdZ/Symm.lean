module

public import Erdos655.PdZ.Param

@[expose] public section

open Finset EuclideanGeometry

namespace Erdos655.PdZ2

/-!
# PdZ2: symmetries of the conic (B11)

Isometries mapping `Z` into `Z` map `Z` onto `Z` (B2). There is no translation (B1). Two
rotations with different centres would give a translation, so all rotations share a centre
and every direct orbit lies on one circle (B3). The indirect orbit is a reflected copy.
-/

/-- Isometries that map the conic into itself. -/
def IsSym (f : MvPolynomial (Fin 2) ℝ) (σ : ℝ² → ℝ²) : Prop :=
  ((∃ g : DirectIsom, σ = g.apply) ∨ (∃ g : IndirectIsom, σ = g.apply)) ∧
    Set.MapsTo σ (polyZeroSet f) (polyZeroSet f)

lemma DirectIsom.e2c_apply (g : DirectIsom) (v : ℝ²) :
    e2c (g.apply v) = g.rot * e2c v + g.trans := by
  simp [DirectIsom.apply]

lemma DirectIsom.isAff0 (g : DirectIsom) : IsAff (fun v => g.apply v 0) :=
  ⟨g.rot.re, -g.rot.im, g.trans.re, fun v => by simp [DirectIsom.apply, c2e, e2c] <;> ring⟩

lemma DirectIsom.isAff1 (g : DirectIsom) : IsAff (fun v => g.apply v 1) :=
  ⟨g.rot.im, g.rot.re, g.trans.im, fun v => by simp [DirectIsom.apply, c2e, e2c] <;> ring⟩

lemma IndirectIsom.isAff0 (g : IndirectIsom) : IsAff (fun v => g.apply v 0) :=
  ⟨g.rot.re, g.rot.im, g.trans.re, fun v => by simp [IndirectIsom.apply, c2e, e2c] <;> ring⟩

lemma IndirectIsom.isAff1 (g : IndirectIsom) : IsAff (fun v => g.apply v 1) :=
  ⟨g.rot.im, -g.rot.re, g.trans.im, fun v => by simp [IndirectIsom.apply, c2e, e2c] <;> ring⟩

lemma IndirectIsom.apply_eq (h : IndirectIsom) (v : ℝ²) :
    h.apply v = IndirectIsom.reflectX.apply (h.toDirectViaReflectX.apply v) := by
  rw [IndirectIsom.apply_toDirectViaReflectX, IndirectIsom.reflectX_apply_self]

lemma IsSym.isAff {f : MvPolynomial (Fin 2) ℝ} {σ : ℝ² → ℝ²} (h : IsSym f σ) :
    IsAff (fun v => σ v 0) ∧ IsAff (fun v => σ v 1) := by
  rcases h.1 with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · exact ⟨DirectIsom.isAff0 g, DirectIsom.isAff1 g⟩
  · exact ⟨IndirectIsom.isAff0 g, IndirectIsom.isAff1 g⟩

lemma IsSym.surjective {f : MvPolynomial (Fin 2) ℝ} {σ : ℝ² → ℝ²} (h : IsSym f σ) :
    Function.Surjective σ := by
  rcases h.1 with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · exact g.apply_bijective.2
  · intro q
    obtain ⟨v, hv⟩ := g.toDirectViaReflectX.apply_bijective.2 (IndirectIsom.reflectX.apply q)
    refine ⟨v, ?_⟩
    rw [IndirectIsom.apply_eq, hv, IndirectIsom.reflectX_apply_self]

/-- A symmetry maps `Z` onto `Z`: preimages of points of `Z` lie in `Z`. -/
lemma IsSym.mem_of_apply_mem {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {T : Finset ℝ²}
    (hT : 5 ≤ T.card) (hTZ : (T : Set ℝ²) ⊆ polyZeroSet f) {σ : ℝ² → ℝ²} (hσ : IsSym f σ)
    {v : ℝ²} (hv : σ v ∈ polyZeroSet f) : v ∈ polyZeroSet f := by
  obtain ⟨h0, h1⟩ := hσ.isAff
  obtain ⟨l, hl⟩ := hf.exists_eq_mul_of_five ((isQ_fv hf.deg).comp h0 h1) hT hTZ
    (fun z hz => hσ.2 (hTZ hz))
  have hl0 : l ≠ 0 := by
    rintro rfl
    apply hf.ne
    refine MvPolynomial.funext fun x => ?_
    obtain ⟨w, hw⟩ := hσ.surjective (WithLp.toLp 2 x)
    have := hl w
    beta_reduce at this
    rw [hw, zero_mul] at this
    simp only [fv] at this
    simpa using this
  have := hl v
  beta_reduce at this
  rw [show fv f (σ v) = 0 from hv, eq_comm, mul_eq_zero] at this
  exact this.resolve_left hl0

lemma no_translation {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {p : ℝ²}
    (hp : p ∈ polyZeroSet f) {w : ℝ²} (hw : w ≠ 0)
    (h : ∀ v ∈ polyZeroSet f, v + w ∈ polyZeroSet f) : False := by
  have h1 := h p hp
  have h2 := h _ h1
  have hne1 : p ≠ p + w := fun e => hw (by rw [show w = (p + w) - p by abel, ← e, sub_self])
  have hne2 : p ≠ p + w + w := by
    intro e; apply hw
    obtain ⟨e0, e1⟩ := pt_eq_iff.mp e
    simp only [PiLp.add_apply] at e0 e1
    apply pt_ext <;> simp <;> linarith
  have hne3 : p + w ≠ p + w + w := fun e => hw (by
    rw [show w = (p + w + w) - (p + w) by abel, ← e, sub_self])
  exact hf.det3_ne_zero hp h1 h2 hne1 hne2 hne3 (by simp only [det3, PiLp.add_apply]; ring)

lemma DirectIsom.trans_eq_zero {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {p : ℝ²}
    (hp : p ∈ polyZeroSet f) {g : DirectIsom}
    (hg : Set.MapsTo g.apply (polyZeroSet f) (polyZeroSet f)) (hr : g.rot = 1) : g.trans = 0 := by
  by_contra ht
  refine no_translation hf hp (w := c2e g.trans)
    (fun h => ht (by rw [← e2c_c2e g.trans, h, e2c_zero])) (fun v hv => ?_)
  have : v + c2e g.trans = g.apply v := by
    apply e2c_injective
    rw [e2c_add, e2c_c2e, DirectIsom.e2c_apply, hr, one_mul]
  rw [this]; exact hg hv

/-- Two rotations in `Sym` have the same centre. -/
lemma DirectIsom.center_eq {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {T : Finset ℝ²}
    (hT : 5 ≤ T.card) (hTZ : (T : Set ℝ²) ⊆ polyZeroSet f) {p : ℝ²} (hp : p ∈ polyZeroSet f)
    {g₁ g₂ : DirectIsom} (h₁ : Set.MapsTo g₁.apply (polyZeroSet f) (polyZeroSet f))
    (h₂ : Set.MapsTo g₂.apply (polyZeroSet f) (polyZeroSet f)) (hr₁ : g₁.rot ≠ 1)
    (hr₂ : g₂.rot ≠ 1) : g₁.trans / (1 - g₁.rot) = g₂.trans / (1 - g₂.rot) := by
  have hw0 : (g₁.rot * g₂.trans + g₁.trans) - (g₂.rot * g₁.trans + g₂.trans) = 0 := by
    by_contra hw0
    refine no_translation hf hp
      (w := c2e ((g₁.rot * g₂.trans + g₁.trans) - (g₂.rot * g₁.trans + g₂.trans)))
      (fun h => hw0 (by
        rw [← e2c_c2e ((g₁.rot * g₂.trans + g₁.trans) - (g₂.rot * g₁.trans + g₂.trans)), h,
          e2c_zero]))
      (fun v hv => ?_)
    have hy : g₂.inv.apply v ∈ polyZeroSet f :=
      IsSym.mem_of_apply_mem hf hT hTZ ⟨Or.inl ⟨g₂, rfl⟩, h₂⟩
        (by rw [DirectIsom.apply_inv_right]; exact hv)
    have hz : g₁.inv.apply (g₂.inv.apply v) ∈ polyZeroSet f :=
      IsSym.mem_of_apply_mem hf hT hTZ ⟨Or.inl ⟨g₁, rfl⟩, h₁⟩
        (by rw [DirectIsom.apply_inv_right]; exact hy)
    have key : v + c2e ((g₁.rot * g₂.trans + g₁.trans) - (g₂.rot * g₁.trans + g₂.trans))
        = g₁.apply (g₂.apply (g₁.inv.apply (g₂.inv.apply v))) := by
      apply e2c_injective
      have hv' : e2c v = e2c (g₂.apply (g₁.apply (g₁.inv.apply (g₂.inv.apply v)))) := by
        rw [DirectIsom.apply_inv_right, DirectIsom.apply_inv_right]
      rw [e2c_add, e2c_c2e, hv']
      simp only [DirectIsom.e2c_apply]
      ring
    rw [key]; exact h₁ (h₂ hz)
  have h1 : (1 - g₁.rot) ≠ 0 := sub_ne_zero.mpr (Ne.symm hr₁)
  have h2 : (1 - g₂.rot) ≠ 0 := sub_ne_zero.mpr (Ne.symm hr₂)
  rw [div_eq_div_iff h1 h2]
  linear_combination hw0

/-- **B11.** Every orbit of `Sym` through a point of `Z` has at most 8 points. -/
lemma Conic.orbit_card_le_eight {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f)
    (hZ2 : ∃ x ∈ polyZeroSet f, ∃ y ∈ polyZeroSet f, x ≠ y) {p : ℝ²} (hp : p ∈ polyZeroSet f)
    {T : Finset ℝ²} (hT : ∀ q ∈ T, ∃ σ, IsSym f σ ∧ σ p = q) : T.card ≤ 8 := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hZ2
  obtain ⟨T5, hT5, hT5Z⟩ := exists_five_points hf hx ⟨y, hy, Ne.symm hxy⟩
  -- the direct orbit lies on one circle
  have center : ∃ c : ℂ, ∀ g : DirectIsom,
      Set.MapsTo g.apply (polyZeroSet f) (polyZeroSet f) →
        ‖e2c (g.apply p) - c‖ = ‖e2c p - c‖ := by
    by_cases hrot : ∃ g₁ : DirectIsom,
        Set.MapsTo g₁.apply (polyZeroSet f) (polyZeroSet f) ∧ g₁.rot ≠ 1
    · obtain ⟨g₁, hg₁, hr₁⟩ := hrot
      refine ⟨g₁.trans / (1 - g₁.rot), fun g hg => ?_⟩
      by_cases hr : g.rot = 1
      · have ht := DirectIsom.trans_eq_zero hf hp hg hr
        rw [DirectIsom.e2c_apply, hr, ht, one_mul, add_zero]
      · have hc := DirectIsom.center_eq hf hT5 hT5Z hp hg hg₁ hr hr₁
        have h1 : (1 - g.rot) ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
        have key := div_mul_cancel₀ g.trans h1
        have : e2c (g.apply p) - g₁.trans / (1 - g₁.rot)
            = g.rot * (e2c p - g₁.trans / (1 - g₁.rot)) := by
          rw [← hc, DirectIsom.e2c_apply]
          linear_combination (-1 : ℂ) * key
        rw [this, norm_mul, g.hrot, one_mul]
    · refine ⟨e2c p, fun g hg => ?_⟩
      have hr : g.rot = 1 := by
        by_contra h; exact hrot ⟨g, hg, h⟩
      have ht := DirectIsom.trans_eq_zero hf hp hg hr
      rw [DirectIsom.e2c_apply, hr, ht, one_mul, add_zero]
  obtain ⟨c, hc⟩ := center
  have hdirect : ∀ g : DirectIsom, Set.MapsTo g.apply (polyZeroSet f) (polyZeroSet f) →
      g.apply p ∈ polyZeroSet f ∩ Metric.sphere (c2e c) ‖e2c p - c‖ := by
    intro g hg
    refine ⟨hg hp, ?_⟩
    rw [Metric.mem_sphere, ← dist_e2c, e2c_c2e, dist_eq_norm]
    exact hc g hg
  -- split `T` into the direct and the indirect part
  have hsplit : T ⊆ T.filter (fun q => ∃ g : DirectIsom,
        Set.MapsTo g.apply (polyZeroSet f) (polyZeroSet f) ∧ g.apply p = q) ∪
      T.filter (fun q => ¬ ∃ g : DirectIsom,
        Set.MapsTo g.apply (polyZeroSet f) (polyZeroSet f) ∧ g.apply p = q) := by
    intro q hq
    by_cases h : ∃ g : DirectIsom,
        Set.MapsTo g.apply (polyZeroSet f) (polyZeroSet f) ∧ g.apply p = q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  have hTd : (T.filter (fun q => ∃ g : DirectIsom,
      Set.MapsTo g.apply (polyZeroSet f) (polyZeroSet f) ∧ g.apply p = q)).card ≤ 4 := by
    apply hf.sphere_card_le_four (c2e c) ‖e2c p - c‖
    intro q hq
    obtain ⟨-, g, hg, rfl⟩ := Finset.mem_filter.mp hq
    exact hdirect g hg
  have hTi : (T.filter (fun q => ¬ ∃ g : DirectIsom,
      Set.MapsTo g.apply (polyZeroSet f) (polyZeroSet f) ∧ g.apply p = q)).card ≤ 4 := by
    set Ti := T.filter (fun q => ¬ ∃ g : DirectIsom,
      Set.MapsTo g.apply (polyZeroSet f) (polyZeroSet f) ∧ g.apply p = q) with hTi_def
    -- every point of `Ti` is the image of `p` under an indirect symmetry
    have hind : ∀ q ∈ Ti, ∃ h : IndirectIsom,
        Set.MapsTo h.apply (polyZeroSet f) (polyZeroSet f) ∧ h.apply p = q := by
      intro q hq
      obtain ⟨hqT, hqd⟩ := Finset.mem_filter.mp hq
      obtain ⟨σ, hσ, hσp⟩ := hT q hqT
      rcases hσ.1 with ⟨g, rfl⟩ | ⟨h, rfl⟩
      · exact absurd ⟨g, hσ.2, hσp⟩ hqd
      · exact ⟨h, hσ.2, hσp⟩
    rcases Ti.eq_empty_or_nonempty with hE | ⟨q₀, hq₀⟩
    · rw [hE]; simp
    obtain ⟨h₀, hh₀, -⟩ := hind q₀ hq₀
    have hσ₀ : IsSym f h₀.apply := ⟨Or.inr ⟨h₀, rfl⟩, hh₀⟩
    let ψ : ℝ² → ℝ² := fun q =>
      h₀.toDirectViaReflectX.inv.apply (IndirectIsom.reflectX.apply q)
    have hψinj : Set.InjOn ψ Ti := fun a _ b _ hab => by
      have := congrArg h₀.toDirectViaReflectX.apply hab
      simp only [ψ, DirectIsom.apply_inv_right] at this
      rw [← IndirectIsom.reflectX_apply_self a, this, IndirectIsom.reflectX_apply_self]
    rw [← Finset.card_image_of_injOn hψinj]
    apply hf.sphere_card_le_four (c2e c) ‖e2c p - c‖
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h, hh, hhp⟩ := hind q hq
    have hgψ : ∀ v, (h₀.toDirectViaReflectX.inv.mul h.toDirectViaReflectX).apply v
        = ψ (h.apply v) := fun v => by
      simp only [ψ, DirectIsom.apply_mul, IndirectIsom.apply_toDirectViaReflectX]
    have hgZ : Set.MapsTo (h₀.toDirectViaReflectX.inv.mul h.toDirectViaReflectX).apply
        (polyZeroSet f) (polyZeroSet f) := by
      intro v hv
      rw [hgψ]
      have hw : h.apply v ∈ polyZeroSet f := hh hv
      have key : h₀.apply (ψ (h.apply v)) = h.apply v := by
        simp only [ψ]
        rw [IndirectIsom.apply_eq h₀, DirectIsom.apply_inv_right,
          IndirectIsom.reflectX_apply_self]
      exact IsSym.mem_of_apply_mem hf hT5 hT5Z hσ₀ (by rw [key]; exact hw)
    rw [← hhp, ← hgψ]
    exact hdirect _ hgZ
  calc T.card ≤ _ := Finset.card_le_card hsplit
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 8 := by omega

end Erdos655.PdZ2
