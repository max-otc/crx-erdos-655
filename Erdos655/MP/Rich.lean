module

public import Erdos655.Angular

@[expose] public section

/-!
# MP-lite L2, L3: rich direct isometries

* `card_fix_pt_le_six`: under `≤ 6` points per circle, at most `6` direct isometries send a fixed
  `p₁` to a fixed `q₁` and a second point `p₂ ≠ p₁` into `Y`.
* `sq_card_le_card_mul_collisions`: Cauchy–Schwarz in collision form.
* L2 `card_rich_directIsom_le`: `λ`-rich direct isometries number at most `12 |Y| / λ²`.
* L3 `card_torusCoset_le`: a torus coset `{g : g z = w}` holds at most `12 / κ` rich elements.
-/

open Finset EuclideanGeometry

namespace Erdos655.MP

open Classical

/-- Points of `Y` that `g` maps into `Y`. -/
noncomputable def matchSet (g : DirectIsom) (Y : Finset ℝ²) : Finset ℝ² :=
  Y.filter fun p => g.apply p ∈ Y

lemma mem_matchSet {g : DirectIsom} {Y : Finset ℝ²} {p : ℝ²} :
    p ∈ matchSet g Y ↔ p ∈ Y ∧ g.apply p ∈ Y := Finset.mem_filter

lemma card_matchSet (g : DirectIsom) (Y : Finset ℝ²) :
    (matchSet g Y).card = g.matchesCount Y := by
  unfold matchSet DirectIsom.matchesCount
  convert rfl

lemma matchSet_subset (g : DirectIsom) (Y : Finset ℝ²) : matchSet g Y ⊆ Y :=
  Finset.filter_subset _ _

lemma matchesCount_le_card (g : DirectIsom) (Y : Finset ℝ²) : g.matchesCount Y ≤ Y.card := by
  rw [← card_matchSet]; exact Finset.card_le_card (matchSet_subset g Y)

/-- The translation `z ↦ z + v`. -/
noncomputable def translation (v : ℂ) : DirectIsom := ⟨1, by simp, v⟩

lemma translation_apply (v : ℂ) (p : ℝ²) : (translation v).apply p = c2e (e2c p + v) := by
  simp [translation, DirectIsom.apply]

lemma apply_c2e (g : DirectIsom) (z : ℂ) : g.apply (c2e z) = c2e (g.rot * z + g.trans) := by
  simp [DirectIsom.apply]

/-- At most `6` direct isometries send `p₁ ↦ q₁` and `p₂` into `Y`, when `p₁ ≠ p₂`. -/
lemma card_fix_pt_le_six {Y : Finset ℝ²}
    (hC : ∀ c r, 0 < r → (Y.filter fun p => dist p c = r).card ≤ 6)
    {p₁ p₂ q₁ : ℝ²} (hp : p₁ ≠ p₂) (A : Finset DirectIsom)
    (hA : ∀ g ∈ A, g.apply p₁ = q₁ ∧ g.apply p₂ ∈ Y) : A.card ≤ 6 := by
  have hr : 0 < dist p₂ p₁ := dist_pos.mpr (Ne.symm hp)
  calc A.card ≤ (Y.filter fun p => dist p q₁ = dist p₂ p₁).card := by
        refine Finset.card_le_card_of_injOn (fun g => g.apply p₂) ?_ ?_
        · intro g hg
          obtain ⟨h1, h2⟩ := hA g hg
          refine Finset.mem_filter.mpr ⟨h2, ?_⟩
          rw [← h1, DirectIsom.dist_apply]
        · intro g hg g' hg' heq
          exact directIsom_unique_of_seg hp ((hA g hg).1.trans (hA g' hg').1.symm) heq
    _ ≤ 6 := hC q₁ _ hr

/-- Cauchy–Schwarz, collision form: `|A|² ≤ |B| · #{(a, a') ∈ A² : f a = f a'}`. -/
lemma sq_card_le_card_mul_collisions {α β : Type*} [DecidableEq β] (A : Finset α) (B : Finset β)
    (f : α → β) (hf : ∀ a ∈ A, f a ∈ B) :
    A.card ^ 2 ≤ B.card * ((A ×ˢ A).filter fun x => f x.1 = f x.2).card := by
  have h1 : A.card = ∑ b ∈ B, (A.filter fun a => f a = b).card :=
    Finset.card_eq_sum_card_fiberwise hf
  have h2 : ((A ×ˢ A).filter fun x => f x.1 = f x.2).card =
      ∑ b ∈ B, (A.filter fun a => f a = b).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => f x.1) (t := B)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [sq, ← Finset.card_product]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, h4⟩, h2, h3.symm.trans h4⟩
      · rintro ⟨⟨h1, h4⟩, h2, h5⟩
        exact ⟨⟨⟨h1, h2⟩, h4.trans h5.symm⟩, h4⟩
    · intro x hx
      exact hf _ (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  rw [h1, h2]
  have key := sq_sum_le_card_mul_sum_sq (s := B) (f := fun b => (A.filter fun a => f a = b).card)
  try simp only [Nat.cast_id] at key
  exact key

/-- `0 < |Y|` and `0 < λ` from `2 ≤ λ |Y|`. -/
lemma pos_of_two_le_mul {lam : ℝ} {N : ℕ} (h : 2 ≤ lam * N) : 0 < lam ∧ (0 : ℝ) < N := by
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at h; linarith
    · exact_mod_cast h0
  refine ⟨?_, hN⟩
  by_contra hneg
  push Not at hneg
  have : lam * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hN.le
  linarith

/-- L2: `λ`-rich direct isometries number at most `12 |Y| / λ²` (`≤ 6` points per circle). -/
theorem card_rich_directIsom_le {Y : Finset ℝ²}
    (hC : ∀ c r, 0 < r → (Y.filter fun p => dist p c = r).card ≤ 6) {lam : ℝ}
    (hlam : 2 ≤ lam * Y.card) (T : Finset DirectIsom)
    (hT : ∀ g ∈ T, lam * Y.card ≤ g.matchesCount Y) :
    (T.card : ℝ) ≤ 12 * Y.card / lam ^ 2 := by
  obtain ⟨hlam0, hN0⟩ := pos_of_two_le_mul hlam
  set N := Y.card with hN
  set a : ℝ := lam * N with ha
  let D := T.sigma fun g => (matchSet g Y).offDiag
  -- upper bound: `(g, (p, p')) ↦ (g p, (p, p'))` has fibres of size `≤ 6`
  have hD_up : D.card ≤ 6 * (N * (N * N - N)) := by
    have := Finset.card_le_mul_card_image_of_maps_to (s := D) (t := Y ×ˢ Y.offDiag)
      (f := fun x => (x.1.apply x.2.1, x.2)) ?_ 6 ?_
    · rw [Finset.card_product, Finset.offDiag_card] at this; exact this
    · intro x hx
      obtain ⟨_, hoff⟩ := Finset.mem_sigma.mp hx
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hoff
      obtain ⟨h1Y, h1g⟩ := mem_matchSet.mp h1
      obtain ⟨h2Y, _⟩ := mem_matchSet.mp h2
      exact Finset.mem_product.mpr ⟨h1g, Finset.mem_offDiag.mpr ⟨h1Y, h2Y, hne⟩⟩
    · intro b _
      by_cases hne : b.2.1 = b.2.2
      · refine le_trans (le_of_eq ?_) (Nat.zero_le 6)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hxb
        obtain ⟨_, hoff⟩ := Finset.mem_sigma.mp hx
        have := (Finset.mem_offDiag.mp hoff).2.2
        rw [← hxb] at hne
        exact this hne
      calc (D.filter fun x => (x.1.apply x.2.1, x.2) = b).card
          ≤ (T.filter fun g => g.apply b.2.1 = b.1 ∧ g.apply b.2.2 ∈ Y).card := by
            refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
            · intro x hx
              obtain ⟨hxD, hxb⟩ := Finset.mem_filter.mp hx
              obtain ⟨hg, hoff⟩ := Finset.mem_sigma.mp hxD
              obtain ⟨_, h2, _⟩ := Finset.mem_offDiag.mp hoff
              rw [← hxb]
              exact Finset.mem_filter.mpr ⟨hg, rfl, (mem_matchSet.mp h2).2⟩
            · intro x hx y hy hxy
              have hx2 := congrArg Prod.snd (Finset.mem_filter.mp hx).2
              have hy2 := congrArg Prod.snd (Finset.mem_filter.mp hy).2
              exact Sigma.ext hxy (heq_of_eq (hx2.trans hy2.symm))
        _ ≤ 6 := card_fix_pt_le_six hC hne _ (fun g hg => (Finset.mem_filter.mp hg).2)
  -- lower bound: `Σ_g m_g (m_g - 1) ≥ |T| a (a - 1)`
  have hD_low : (T.card : ℝ) * (a * (a - 1)) ≤ D.card := by
    have hcard : (D.card : ℝ) = ∑ g ∈ T, ((matchSet g Y).offDiag.card : ℝ) := by
      rw [Finset.card_sigma]; push_cast; rfl
    rw [hcard]
    have : ∑ _g ∈ T, a * (a - 1) ≤ ∑ g ∈ T, ((matchSet g Y).offDiag.card : ℝ) := by
      refine Finset.sum_le_sum fun g hg => ?_
      have hm : a ≤ ((matchSet g Y).card : ℝ) := by rw [card_matchSet]; exact hT g hg
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
      nlinarith
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hD_upR : (D.card : ℝ) ≤ 6 * (N : ℝ) ^ 3 := by
    have h1 : D.card ≤ 6 * (N * (N * N)) :=
      le_trans hD_up (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left N (Nat.sub_le _ _)))
    have h2 : ((D.card : ℕ) : ℝ) ≤ ((6 * (N * (N * N)) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    nlinarith
  have ht : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have h1 : (T.card : ℝ) * a ^ 2 ≤ 12 * (N : ℝ) ^ 3 := by
    have : (T.card : ℝ) * a ^ 2 ≤ 2 * ((T.card : ℝ) * (a * (a - 1))) := by
      nlinarith [mul_nonneg ht (mul_nonneg (by linarith : (0 : ℝ) ≤ a) (by linarith : (0 : ℝ) ≤ a - 2))]
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h2 : (T.card : ℝ) * lam ^ 2 * (N : ℝ) ^ 2 ≤ 12 * N * (N : ℝ) ^ 2 := by
    have : (T.card : ℝ) * lam ^ 2 * (N : ℝ) ^ 2 = (T.card : ℝ) * a ^ 2 := by rw [ha]; ring
    rw [this]; nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- L3: a torus coset `{g : g z = w}` holds at most `12 / κ` elements of a `κ`-rich family. -/
theorem card_torusCoset_le {Y : Finset ℝ²}
    (hC : ∀ c r, 0 < r → (Y.filter fun p => dist p c = r).card ≤ 6) {κ : ℝ}
    (hκ : 2 ≤ κ * Y.card) (S : Finset DirectIsom)
    (hS : ∀ g ∈ S, κ * Y.card ≤ g.matchesCount Y) (z w : ℂ) :
    ((S.filter fun g => g.rot * z + g.trans = w).card : ℝ) ≤ 12 / κ := by
  obtain ⟨hκ0, hN0⟩ := pos_of_two_le_mul hκ
  set A := S.filter fun g => g.rot * z + g.trans = w with hAdef
  have hA : ∀ g ∈ A, g.apply (c2e z) = c2e w := by
    intro g hg
    rw [apply_c2e, (Finset.mem_filter.mp hg).2]
  let D := A.sigma fun g => (matchSet g Y).erase (c2e z)
  have hD_up : D.card ≤ 6 * Y.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun x => x.2) ?_ 6 ?_
    · intro x hx
      obtain ⟨_, h⟩ := Finset.mem_sigma.mp hx
      exact matchSet_subset _ _ (Finset.mem_of_mem_erase h)
    · intro p _
      by_cases hpz : c2e z = p
      · refine le_trans (le_of_eq ?_) (Nat.zero_le 6)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hxp
        obtain ⟨_, h⟩ := Finset.mem_sigma.mp hx
        exact (Finset.ne_of_mem_erase h) (hxp.trans hpz.symm)
      calc (D.filter fun x => x.2 = p).card
          ≤ (A.filter fun g => g.apply (c2e z) = c2e w ∧ g.apply p ∈ Y).card := by
            refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
            · intro x hx
              obtain ⟨hxD, hxp⟩ := Finset.mem_filter.mp hx
              obtain ⟨hg, h⟩ := Finset.mem_sigma.mp hxD
              have h' := (mem_matchSet.mp (Finset.mem_of_mem_erase h)).2
              rw [hxp] at h'
              exact Finset.mem_filter.mpr ⟨hg, hA _ hg, h'⟩
            · intro x hx y hy hxy
              have hx2 := (Finset.mem_filter.mp hx).2
              have hy2 := (Finset.mem_filter.mp hy).2
              exact Sigma.ext hxy (heq_of_eq (hx2.trans hy2.symm))
        _ ≤ 6 := card_fix_pt_le_six hC hpz _ (fun g hg => (Finset.mem_filter.mp hg).2)
  have hD_low : (A.card : ℝ) * (κ * Y.card - 1) ≤ D.card := by
    have hcard : (D.card : ℝ) = ∑ g ∈ A, (((matchSet g Y).erase (c2e z)).card : ℝ) := by
      rw [Finset.card_sigma]; push_cast; rfl
    rw [hcard]
    have : ∑ _g ∈ A, (κ * Y.card - 1) ≤ ∑ g ∈ A, (((matchSet g Y).erase (c2e z)).card : ℝ) := by
      refine Finset.sum_le_sum fun g hg => ?_
      have hm : κ * Y.card ≤ ((matchSet g Y).card : ℝ) := by
        rw [card_matchSet]; exact hS g (Finset.mem_filter.mp hg).1
      have h1 := Finset.pred_card_le_card_erase (s := matchSet g Y) (a := c2e z)
      have h2 : (matchSet g Y).card ≤ ((matchSet g Y).erase (c2e z)).card + 1 := by omega
      have h3 : ((matchSet g Y).card : ℝ) ≤ (((matchSet g Y).erase (c2e z)).card : ℝ) + 1 := by
        exact_mod_cast h2
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hD_upR : (D.card : ℝ) ≤ 6 * Y.card := by exact_mod_cast hD_up
  have ha : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  rw [le_div_iff₀ hκ0]
  have h1 : (A.card : ℝ) * κ * Y.card ≤ 12 * Y.card := by
    nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ κ * Y.card - 2)]
  exact le_of_mul_le_mul_right (by linarith) hN0

end Erdos655.MP
