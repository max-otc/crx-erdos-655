module

public import Erdos655.MP.Energy

@[expose] public section

/-!
# MP-lite L5: the PRNRW energy bound in `SE(2)` from Rudnev over `ℂ`

`HypRudnevC` is Rudnev's point–plane bound over `ℂ` (dual form, de Zeeuw Thm 1), a hypothesis
here; `Erdos655.hypRudnevC` in `Erdos655/Final.lean` proves it.

Proof of `prnrw_SE2` (PRNRW §3.1): `g⁻¹ h = u⁻¹ v` forces `g₁ v₁ = u₁ h₁ =: C`. For each `C` the
pairs `𝒞_C = {(g, v) ∈ S² : g₁ v₁ = C}` give points `(g₁, g₂, g₁ v₂)` and planes
`u₂ x - u₁ y - z + u₁ h₂ = 0`; incidence is the energy equation. A line holds `≤ V` points
(parallel to the `z`-axis, or `g₁` constant) or `≤ H` points (a torus coset). Then
`|𝒞_C| ≤ V |S|`, `Σ_C |𝒞_C| = |S|²`.
-/

open Finset

namespace Erdos655.MP

open Classical

/-- Rudnev's point–plane incidence bound over `ℂ`: `|P| ≤ |Q|`, at most `k` points of `P` on a
line, then `I(P, Q) ≤ C (|P|^{1/2} |Q| + k |Q|)`. -/
def HypRudnevC : Prop := ∃ C > (0 : ℝ), ∀ (P : Finset (Fin 3 → ℂ))
    (Q : Finset (AffineSubspace ℂ (Fin 3 → ℂ))) (k : ℕ),
    (∀ q ∈ Q, Module.finrank ℂ q.direction = 2) → P.card ≤ Q.card →
    (∀ L : AffineSubspace ℂ (Fin 3 → ℂ), Module.finrank ℂ L.direction = 1 →
      (P.filter (· ∈ L)).card ≤ k) →
    (((P ×ˢ Q).filter fun pq => pq.1 ∈ pq.2).card : ℝ) ≤
      C * ((P.card : ℝ) ^ (1/2 : ℝ) * Q.card + k * Q.card)

lemma vec3_zero (a b c : ℂ) : (![a, b, c] : Fin 3 → ℂ) 0 = a := rfl
lemma vec3_one (a b c : ℂ) : (![a, b, c] : Fin 3 → ℂ) 1 = b := rfl
lemma vec3_two (a b c : ℂ) : (![a, b, c] : Fin 3 → ℂ) 2 = c := rfl

/-- The point of the pair `(g, v)`: `(g₁, g₂, g₁ v₂)`. -/
noncomputable def pt (g v : DirectIsom) : Fin 3 → ℂ := ![g.rot, g.trans, g.rot * v.trans]

lemma pt_zero (g v : DirectIsom) : pt g v 0 = g.rot := rfl
lemma pt_one (g v : DirectIsom) : pt g v 1 = g.trans := rfl
lemma pt_two (g v : DirectIsom) : pt g v 2 = g.rot * v.trans := rfl

/-- The linear form `x ↦ a x₀ - b x₁ - x₂`. -/
noncomputable def planeForm (a b : ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun x := a * x 0 - b * x 1 - x 2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma planeForm_apply (a b : ℂ) (x : Fin 3 → ℂ) : planeForm a b x = a * x 0 - b * x 1 - x 2 := rfl

/-- The plane of the pair `(u, h)`: `u₂ x - u₁ y - z + u₁ h₂ = 0`. -/
noncomputable def pl (u h : DirectIsom) : AffineSubspace ℂ (Fin 3 → ℂ) :=
  AffineSubspace.mk' ![0, 0, u.rot * h.trans] (LinearMap.ker (planeForm u.trans u.rot))

lemma mem_pl {u h : DirectIsom} {x : Fin 3 → ℂ} :
    x ∈ pl u h ↔ u.trans * x 0 - u.rot * x 1 - x 2 + u.rot * h.trans = 0 := by
  unfold pl
  rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, planeForm_apply]
  simp only [Pi.sub_apply, vec3_zero, vec3_one, vec3_two]
  constructor <;> intro hx <;> linear_combination hx

lemma finrank_pl (u h : DirectIsom) : Module.finrank ℂ (pl u h).direction = 2 := by
  unfold pl
  rw [AffineSubspace.direction_mk']
  have hsurj : Function.Surjective (planeForm u.trans u.rot) := by
    intro c
    refine ⟨![0, 0, -c], ?_⟩
    rw [planeForm_apply, vec3_zero, vec3_one, vec3_two]; ring
  have hrn := LinearMap.finrank_range_add_finrank_ker (planeForm u.trans u.rot)
  rw [LinearMap.range_eq_top_of_surjective _ hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrn
  omega

lemma pt_inj {g v g' v' : DirectIsom} (h : pt g v = pt g' v')
    (hC : g.rot * v.rot = g'.rot * v'.rot) : g = g' ∧ v = v' := by
  have e0 : g.rot = g'.rot := by
    have := congrFun h 0; rwa [pt_zero, pt_zero] at this
  have e1 : g.trans = g'.trans := by
    have := congrFun h 1; rwa [pt_one, pt_one] at this
  have e2 : g.rot * v.trans = g'.rot * v'.trans := by
    have := congrFun h 2; rwa [pt_two, pt_two] at this
  have hg : g = g' := DirectIsom.ext e0 e1
  subst hg
  exact ⟨rfl, DirectIsom.ext (mul_left_cancel₀ g.rot_ne_zero hC)
    (mul_left_cancel₀ g.rot_ne_zero e2)⟩

lemma pl_inj {u h u' h' : DirectIsom} (hp : pl u h = pl u' h')
    (hC : u.rot * h.rot = u'.rot * h'.rot) : u = u' ∧ h = h' := by
  have m1 : (![0, 0, u.rot * h.trans] : Fin 3 → ℂ) ∈ pl u' h' := by
    rw [← hp, mem_pl, vec3_zero, vec3_one, vec3_two]; ring
  have m2 : (![1, 0, u.trans + u.rot * h.trans] : Fin 3 → ℂ) ∈ pl u' h' := by
    rw [← hp, mem_pl, vec3_zero, vec3_one, vec3_two]; ring
  have m3 : (![0, 1, -u.rot + u.rot * h.trans] : Fin 3 → ℂ) ∈ pl u' h' := by
    rw [← hp, mem_pl, vec3_zero, vec3_one, vec3_two]; ring
  rw [mem_pl, vec3_zero, vec3_one, vec3_two] at m1 m2 m3
  have htr : u.trans = u'.trans := by linear_combination m1 - m2
  have hrot : u.rot = u'.rot := by linear_combination m3 - m1
  have hu : u = u' := DirectIsom.ext hrot htr
  subst hu
  refine ⟨rfl, DirectIsom.ext (mul_left_cancel₀ u.rot_ne_zero hC)
    (mul_left_cancel₀ u.rot_ne_zero (by linear_combination -m1))⟩

/-- `g⁻¹ h = u⁻¹ v` forces `g₁ v₁ = u₁ h₁`. -/
lemma energy_rot {g h u v : DirectIsom} (heq : g.inv.mul h = u.inv.mul v) :
    g.rot * v.rot = u.rot * h.rot := by
  have hr := congrArg DirectIsom.rot heq
  simp only [DirectIsom.mul, DirectIsom.inv] at hr
  have hg' : g.rot * g.rot⁻¹ = 1 := mul_inv_cancel₀ g.rot_ne_zero
  have hu' : u.rot * u.rot⁻¹ = 1 := mul_inv_cancel₀ u.rot_ne_zero
  linear_combination (-(g.rot * u.rot)) * hr + (u.rot * h.rot) * hg' + (-(g.rot * v.rot)) * hu'

/-- `g⁻¹ h = u⁻¹ v` puts the point of `(g, v)` on the plane of `(u, h)`. -/
lemma energy_inc {g h u v : DirectIsom} (heq : g.inv.mul h = u.inv.mul v) : pt g v ∈ pl u h := by
  have ht := congrArg DirectIsom.trans heq
  simp only [DirectIsom.mul, DirectIsom.inv] at ht
  have hg' : g.rot * g.rot⁻¹ = 1 := mul_inv_cancel₀ g.rot_ne_zero
  have hu' : u.rot * u.rot⁻¹ = 1 := mul_inv_cancel₀ u.rot_ne_zero
  rw [mem_pl, pt_zero, pt_one, pt_two]
  linear_combination (g.rot * u.rot) * ht + (u.rot * g.trans - u.rot * h.trans) * hg' +
    (g.rot * v.trans - g.rot * u.trans) * hu'

/-- A line of `ℂ³` has a direction vector `d ≠ 0`. -/
lemma exists_dir_of_finrank_one {L : AffineSubspace ℂ (Fin 3 → ℂ)}
    (hL : Module.finrank ℂ L.direction = 1) :
    ∃ d : Fin 3 → ℂ, d ≠ 0 ∧ ∀ x ∈ L, ∀ y ∈ L, ∃ c : ℂ, x - y = c • d := by
  obtain ⟨w, hw, hspan⟩ := finrank_eq_one_iff'.mp hL
  refine ⟨(w : Fin 3 → ℂ), fun h => hw (Subtype.ext h), fun x hx y hy => ?_⟩
  obtain ⟨c, hc⟩ := hspan ⟨x -ᵥ y, AffineSubspace.vsub_mem_direction hx hy⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  rw [Submodule.coe_smul] at this
  rw [← vsub_eq_sub]
  exact this.symm

/-- Collinearity (PRNRW §3.1): points of one `C`-class on a line number at most `V + H`. -/
lemma card_line_aux {S : Finset DirectIsom} {V H : ℕ}
    (hV : ∀ a : ℂ, (S.filter (·.rot = a)).card ≤ V)
    (hH : ∀ z w : ℂ, (S.filter fun g => g.rot * z + g.trans = w).card ≤ H) (C : ℂ)
    (L : AffineSubspace ℂ (Fin 3 → ℂ)) (hL : Module.finrank ℂ L.direction = 1)
    (A : Finset (DirectIsom × DirectIsom))
    (hA : ∀ x ∈ A, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1.rot * x.2.rot = C ∧ pt x.1 x.2 ∈ L) :
    A.card ≤ V + H := by
  rcases A.eq_empty_or_nonempty with hAe | ⟨x₀, hx₀⟩
  · rw [hAe, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨d, _, hdir⟩ := exists_dir_of_finrank_one hL
  have hcoef : ∀ x ∈ A, ∃ c : ℂ, pt x.1 x.2 - pt x₀.1 x₀.2 = c • d := fun x hx =>
    hdir _ (hA x hx).2.2.2 _ (hA x₀ hx₀).2.2.2
  have hc0 : ∀ x : DirectIsom × DirectIsom, ∀ c : ℂ, pt x.1 x.2 - pt x₀.1 x₀.2 = c • d →
      x.1.rot - x₀.1.rot = c * d 0 ∧ x.1.trans - x₀.1.trans = c * d 1 ∧
      x.1.rot * x.2.trans - x₀.1.rot * x₀.2.trans = c * d 2 := by
    intro x c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  by_cases hvert : d 0 = 0 ∧ d 1 = 0
  · have hsame : ∀ x ∈ A, x.1 = x₀.1 := by
      intro x hx
      obtain ⟨c, hc⟩ := hcoef x hx
      obtain ⟨e0, e1, -⟩ := hc0 x c hc
      rw [hvert.1, mul_zero, sub_eq_zero] at e0
      rw [hvert.2, mul_zero, sub_eq_zero] at e1
      exact DirectIsom.ext e0 e1
    calc A.card ≤ (S.filter (·.rot = x₀.2.rot)).card := by
          refine Finset.card_le_card_of_injOn (fun x => x.2) ?_ ?_
          · intro x hx
            obtain ⟨_, h2, h3, _⟩ := hA x hx
            refine Finset.mem_filter.mpr ⟨h2, ?_⟩
            have h3₀ := (hA x₀ hx₀).2.2.1
            rw [hsame x hx] at h3
            exact mul_left_cancel₀ x₀.1.rot_ne_zero (h3.trans h3₀.symm)
          · intro x hx y hy hxy
            exact Prod.ext ((hsame x hx).trans (hsame y hy).symm) hxy
      _ ≤ V := hV _
      _ ≤ V + H := Nat.le_add_right _ _
  · have hinj : Set.InjOn (fun x : DirectIsom × DirectIsom => x.1) A := by
      intro x hx y hy hxy
      have hxy' : x.1 = y.1 := hxy
      obtain ⟨c, hc⟩ := hcoef x hx
      obtain ⟨c', hc'⟩ := hcoef y hy
      obtain ⟨e0, e1, e2⟩ := hc0 x c hc
      obtain ⟨e0', e1', e2'⟩ := hc0 y c' hc'
      rw [hxy'] at e0 e1 e2
      have hcc : c = c' := by
        rcases not_and_or.mp hvert with h | h
        · have : (c - c') * d 0 = 0 := by linear_combination e0' - e0
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h)
        · have : (c - c') * d 1 = 0 := by linear_combination e1' - e1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h)
      rw [hcc] at e2
      have htr : x.2.trans = y.2.trans :=
        mul_left_cancel₀ y.1.rot_ne_zero (by linear_combination e2 - e2')
      have hrot : x.2.rot = y.2.rot := by
        have h1 := (hA x hx).2.2.1
        have h2 := (hA y hy).2.2.1
        rw [hxy'] at h1
        exact mul_left_cancel₀ y.1.rot_ne_zero (h1.trans h2.symm)
      exact Prod.ext hxy' (DirectIsom.ext hrot htr)
    by_cases hd0 : d 0 = 0
    · calc A.card ≤ (S.filter (·.rot = x₀.1.rot)).card := by
            refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ hinj
            intro x hx
            refine Finset.mem_filter.mpr ⟨(hA x hx).1, ?_⟩
            obtain ⟨c, hc⟩ := hcoef x hx
            obtain ⟨e0, -, -⟩ := hc0 x c hc
            rw [hd0, mul_zero, sub_eq_zero] at e0
            exact e0
        _ ≤ V := hV _
        _ ≤ V + H := Nat.le_add_right _ _
    · calc A.card ≤ (S.filter fun g => g.rot * (-(d 1 / d 0)) + g.trans =
              x₀.1.trans - d 1 / d 0 * x₀.1.rot).card := by
            refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ hinj
            intro x hx
            refine Finset.mem_filter.mpr ⟨(hA x hx).1, ?_⟩
            obtain ⟨c, hc⟩ := hcoef x hx
            obtain ⟨e0, e1, -⟩ := hc0 x c hc
            have hα : d 1 / d 0 * d 0 = d 1 := div_mul_cancel₀ (d 1) hd0
            linear_combination (-(d 1 / d 0)) * e0 + e1 - c * hα
        _ ≤ H := hH _ _
        _ ≤ V + H := Nat.le_add_left _ _

/-- Collinearity for the point set of a `C`-class. -/
lemma card_line_le {S : Finset DirectIsom} {V H : ℕ}
    (hV : ∀ a : ℂ, (S.filter (·.rot = a)).card ≤ V)
    (hH : ∀ z w : ℂ, (S.filter fun g => g.rot * z + g.trans = w).card ≤ H) (C : ℂ)
    (L : AffineSubspace ℂ (Fin 3 → ℂ)) (hL : Module.finrank ℂ L.direction = 1) :
    ((((S ×ˢ S).filter fun x => x.1.rot * x.2.rot = C).image fun x => pt x.1 x.2).filter
      (· ∈ L)).card ≤ V + H := by
  rw [Finset.filter_image]
  refine Finset.card_image_le.trans (card_line_aux hV hH C L hL _ ?_)
  intro x hx
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
  obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
  obtain ⟨h5, h6⟩ := Finset.mem_product.mp h3
  exact ⟨h5, h6, h4, h2⟩

/-- L5 (PRNRW Thm 2.1 in `SE(2)`): with at most `V` elements per rotation class and at most `H`
per torus coset, `E(S) ≤ C_P (V^{1/2} |S|^{5/2} + (V + H) |S|²)`. -/
theorem prnrw_SE2 (hR : HypRudnevC) : ∃ C_P > (0 : ℝ), ∀ (S : Finset DirectIsom) (V H : ℕ),
    (∀ a : ℂ, (S.filter (·.rot = a)).card ≤ V) →
    (∀ z w : ℂ, (S.filter fun g => g.rot * z + g.trans = w).card ≤ H) →
    (grpEnergy S : ℝ) ≤ C_P * ((V : ℝ) ^ (1/2 : ℝ) * (S.card : ℝ) ^ (5/2 : ℝ) +
      ((V : ℝ) + H) * (S.card : ℝ) ^ 2) := by
  obtain ⟨CR, hCR, hrud⟩ := hR
  refine ⟨CR, hCR, fun S V H hV hH => ?_⟩
  let cC : ℂ → Finset (DirectIsom × DirectIsom) := fun C =>
    (S ×ˢ S).filter fun x => x.1.rot * x.2.rot = C
  let Pt : ℂ → Finset (Fin 3 → ℂ) := fun C => (cC C).image fun x => pt x.1 x.2
  let Pl : ℂ → Finset (AffineSubspace ℂ (Fin 3 → ℂ)) := fun C =>
    (cC C).image fun x => pl x.1 x.2
  let Cs := (S ×ˢ S).image fun x => x.1.rot * x.2.rot
  have hPt : ∀ C, (Pt C).card = (cC C).card := by
    intro C
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxC := (Finset.mem_filter.mp hx).2
    have hyC := (Finset.mem_filter.mp hy).2
    obtain ⟨e1, e2⟩ := pt_inj hxy (hxC.trans hyC.symm)
    exact Prod.ext e1 e2
  have hPl : ∀ C, (Pl C).card = (cC C).card := by
    intro C
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxC := (Finset.mem_filter.mp hx).2
    have hyC := (Finset.mem_filter.mp hy).2
    obtain ⟨e1, e2⟩ := pl_inj hxy (hxC.trans hyC.symm)
    exact Prod.ext e1 e2
  -- Rudnev in each class
  have hI : ∀ C, ((((Pt C) ×ˢ (Pl C)).filter fun pq => pq.1 ∈ pq.2).card : ℝ) ≤
      CR * (((cC C).card : ℝ) ^ (1/2 : ℝ) * (cC C).card + ((V : ℝ) + H) * (cC C).card) := by
    intro C
    have hfin : ∀ q ∈ Pl C, Module.finrank ℂ q.direction = 2 := by
      intro q hq
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
      exact finrank_pl _ _
    have := hrud (Pt C) (Pl C) (V + H) hfin ((hPt C).trans (hPl C).symm).le
      (fun L hL => card_line_le hV hH C L hL)
    rw [hPt, hPl] at this
    push_cast at this
    exact this
  -- the energy splits over `C`
  have hE : grpEnergy S ≤ ∑ C ∈ Cs, (((Pt C) ×ˢ (Pl C)).filter fun pq => pq.1 ∈ pq.2).card := by
    unfold grpEnergy
    have hmaps : ∀ q ∈ (S ×ˢ S ×ˢ S ×ˢ S).filter
        (fun q => q.1.inv.mul q.2.1 = q.2.2.1.inv.mul q.2.2.2), q.1.rot * q.2.2.2.rot ∈ Cs := by
      intro q hq
      obtain ⟨hg, hq4⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      obtain ⟨_, hq4⟩ := Finset.mem_product.mp hq4
      obtain ⟨_, hv⟩ := Finset.mem_product.mp hq4
      exact Finset.mem_image.mpr ⟨(q.1, q.2.2.2), Finset.mem_product.mpr ⟨hg, hv⟩, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_le_sum
    intro C _
    refine Finset.card_le_card_of_injOn (fun q => (pt q.1 q.2.2.2, pl q.2.2.1 q.2.1)) ?_ ?_
    · intro q hq
      obtain ⟨hqE, hqC⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq4, heq⟩ := Finset.mem_filter.mp hqE
      obtain ⟨hg, hq4⟩ := Finset.mem_product.mp hq4
      obtain ⟨hh, hq4⟩ := Finset.mem_product.mp hq4
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hq4
      have hrot := energy_rot heq
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, energy_inc heq⟩
      · exact Finset.mem_image.mpr ⟨(q.1, q.2.2.2),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg, hv⟩, hqC⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(q.2.2.1, q.2.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hh⟩, hrot.symm.trans hqC⟩, rfl⟩
    · intro q hq q' hq' hqq
      obtain ⟨hqE, hqC⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqE', hqC'⟩ := Finset.mem_filter.mp hq'
      have heq := (Finset.mem_filter.mp hqE).2
      have heq' := (Finset.mem_filter.mp hqE').2
      have hC1 : q.1.rot * q.2.2.2.rot = q'.1.rot * q'.2.2.2.rot := hqC.trans hqC'.symm
      have hC2 : q.2.2.1.rot * q.2.1.rot = q'.2.2.1.rot * q'.2.1.rot :=
        (energy_rot heq).symm.trans (hC1.trans (energy_rot heq'))
      obtain ⟨e1, e4⟩ := pt_inj (congrArg Prod.fst hqq) hC1
      obtain ⟨e3, e2⟩ := pl_inj (congrArg Prod.snd hqq) hC2
      exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
  -- class sizes
  have hNle : ∀ C, (cC C).card ≤ V * S.card := by
    intro C
    refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := S) ?_ V ?_
    · intro x hx
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    · intro g _
      calc ((cC C).filter fun x => x.1 = g).card ≤ (S.filter (·.rot = C / g.rot)).card := by
            refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
            · intro x hx
              obtain ⟨hxC, hx1⟩ := Finset.mem_filter.mp hx
              obtain ⟨hxS, hxr⟩ := Finset.mem_filter.mp hxC
              refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hxS).2, ?_⟩
              rw [← hx1, eq_div_iff x.1.rot_ne_zero]
              linear_combination hxr
            · intro x hx y hy hxy
              exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
                hxy
        _ ≤ V := hV _
  have hsumN : ∑ C ∈ Cs, ((cC C).card : ℝ) = (S.card : ℝ) ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun x : DirectIsom × DirectIsom => x.1.rot * x.2.rot) (s := S ×ˢ S) (t := Cs)
      (fun x hx => Finset.mem_image_of_mem _ hx)
    rw [Finset.card_product] at h
    have h' : ((S.card * S.card : ℕ) : ℝ) = ∑ C ∈ Cs, ((cC C).card : ℝ) := by
      rw [h]; push_cast; rfl
    rw [← h']; push_cast; ring
  -- assemble
  have hER : (grpEnergy S : ℝ) ≤ ∑ C ∈ Cs,
      CR * (((cC C).card : ℝ) ^ (1/2 : ℝ) * (cC C).card + ((V : ℝ) + H) * (cC C).card) := by
    have h1 : (grpEnergy S : ℝ) ≤
        ∑ C ∈ Cs, ((((Pt C) ×ˢ (Pl C)).filter fun pq => pq.1 ∈ pq.2).card : ℝ) := by
      exact_mod_cast hE
    exact h1.trans (Finset.sum_le_sum fun C _ => hI C)
  set K : ℝ := CR * (((V : ℝ) * S.card) ^ (1/2 : ℝ) + ((V : ℝ) + H)) with hK
  have hterm : ∀ C ∈ Cs, CR * (((cC C).card : ℝ) ^ (1/2 : ℝ) * (cC C).card +
      ((V : ℝ) + H) * (cC C).card) ≤ K * (cC C).card := by
    intro C _
    have hN0 : (0 : ℝ) ≤ (cC C).card := Nat.cast_nonneg _
    have hNV : ((cC C).card : ℝ) ≤ (V : ℝ) * S.card := by exact_mod_cast hNle C
    have hpow : ((cC C).card : ℝ) ^ (1/2 : ℝ) ≤ ((V : ℝ) * S.card) ^ (1/2 : ℝ) :=
      Real.rpow_le_rpow hN0 hNV (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hN0) hCR.le
    rw [hK]
    nlinarith
  have hsum : ∑ C ∈ Cs, K * ((cC C).card : ℝ) = K * (S.card : ℝ) ^ 2 := by
    rw [← Finset.mul_sum, hsumN]
  have hfinal : K * (S.card : ℝ) ^ 2 = CR * ((V : ℝ) ^ (1/2 : ℝ) * (S.card : ℝ) ^ (5/2 : ℝ) +
      ((V : ℝ) + H) * (S.card : ℝ) ^ 2) := by
    rw [hK, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have e : (S.card : ℝ) ^ (5/2 : ℝ) = (S.card : ℝ) ^ (1/2 : ℝ) * (S.card : ℝ) ^ 2 := by
      rw [show (5/2 : ℝ) = 1/2 + 2 by norm_num, Real.rpow_add' (Nat.cast_nonneg _) (by norm_num),
        Real.rpow_two]
    rw [e]; ring
  calc (grpEnergy S : ℝ) ≤ _ := hER
    _ ≤ ∑ C ∈ Cs, K * ((cC C).card : ℝ) := Finset.sum_le_sum hterm
    _ = _ := by rw [hsum, hfinal]

end Erdos655.MP
