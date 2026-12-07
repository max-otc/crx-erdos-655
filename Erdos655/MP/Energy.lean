module

public import Erdos655.MP.Rich

@[expose] public section

/-!
# MP-lite L4, L8: group energy and rich translations

* `grpEnergy S = #{(g, h, u, v) ∈ S⁴ : g⁻¹ h = u⁻¹ v}`.
* `exists_rich_pairs`: Cauchy–Schwarz over `Y` gives `≥ κ² |S|² / 2` pairs `(g, h)` whose
  quotient `h g⁻¹` (it maps `g p ↦ h p`) is `κ² / 2`-rich.
* L4 `grpEnergy_ge`: `κ⁸ |S|⁴ ≤ 192 |Y| E(S)`.
* L8 `many_rich_translations_of_vertical`: a family with one rotation part gives
  `≥ κ² |F| / 2 - 1` rich non-zero translations `g_j g_i⁻¹`.
-/

open Finset EuclideanGeometry

namespace Erdos655.MP

open Classical

/-- Group energy `#{(g, h, u, v) ∈ S⁴ : g⁻¹ h = u⁻¹ v}`. -/
noncomputable def grpEnergy (S : Finset DirectIsom) : ℕ :=
  ((S ×ˢ S ×ˢ S ×ˢ S).filter fun q => q.1.inv.mul q.2.1 = q.2.2.1.inv.mul q.2.2.2).card

/-- Right quotients equal implies left quotients equal (coordinates permuted). -/
lemma inv_mul_eq_of_mul_inv_eq {g h u v : DirectIsom} (heq : h.mul g.inv = v.mul u.inv) :
    h.inv.mul v = g.inv.mul u := by
  apply DirectIsom.ext_of_apply_eq
  intro p
  have h1 := congrArg (fun f : DirectIsom => f.apply (u.apply p)) heq
  simp only [DirectIsom.apply_mul, DirectIsom.apply_inv_left] at h1
  rw [DirectIsom.apply_mul, DirectIsom.apply_mul, ← h1, DirectIsom.apply_inv_left]

/-- Two isometries with one rotation part: `h g⁻¹` is the translation by `h.trans - g.trans`. -/
lemma mul_inv_eq_translation {g h : DirectIsom} (hrot : g.rot = h.rot) :
    h.mul g.inv = translation (h.trans - g.trans) := by
  have hr : g.rot * g.rot⁻¹ = 1 := mul_inv_cancel₀ g.rot_ne_zero
  apply DirectIsom.ext
  · simp only [DirectIsom.mul, DirectIsom.inv, translation]
    rw [← hrot]; exact hr
  · simp only [DirectIsom.mul, DirectIsom.inv, translation]
    rw [← hrot]
    linear_combination (-g.trans) * hr

/-- Cauchy–Schwarz over `Y`: at least `κ² |S|² / 2` pairs `(g, h) ∈ S²` have a `κ² / 2`-rich
quotient `h g⁻¹`. -/
lemma exists_rich_pairs {Y : Finset ℝ²} (hY : 0 < Y.card) {κ : ℝ} (hκ : 0 < κ)
    (S : Finset DirectIsom) (hS : ∀ g ∈ S, κ * Y.card ≤ g.matchesCount Y) :
    ∃ P ⊆ S ×ˢ S, κ ^ 2 * (S.card : ℝ) ^ 2 / 2 ≤ P.card ∧
      ∀ x ∈ P, κ ^ 2 / 2 * Y.card ≤ (x.2.mul x.1.inv).matchesCount Y := by
  have hN : (0 : ℝ) < Y.card := by exact_mod_cast hY
  let I := S.sigma fun g => matchSet g Y
  have hI : κ * Y.card * S.card ≤ (I.card : ℝ) := by
    have hcard : (I.card : ℝ) = ∑ g ∈ S, ((matchSet g Y).card : ℝ) := by
      rw [Finset.card_sigma]; push_cast; rfl
    rw [hcard]
    have : ∑ _g ∈ S, κ * (Y.card : ℝ) ≤ ∑ g ∈ S, ((matchSet g Y).card : ℝ) :=
      Finset.sum_le_sum fun g hg => by rw [card_matchSet]; exact hS g hg
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  let Coll := (I ×ˢ I).filter fun x => x.1.2 = x.2.2
  have hcs : I.card ^ 2 ≤ Y.card * Coll.card :=
    sq_card_le_card_mul_collisions I Y (fun x => x.2)
      (fun x hx => matchSet_subset _ _ (Finset.mem_sigma.mp hx).2)
  let c : DirectIsom × DirectIsom → ℕ := fun gh => (Coll.filter fun x => (x.1.1, x.2.1) = gh).card
  have hColl : Coll.card = ∑ gh ∈ S ×ˢ S, c gh := by
    refine Finset.card_eq_sum_card_fiberwise
      (f := fun x : (Σ _ : DirectIsom, ℝ²) × (Σ _ : DirectIsom, ℝ²) => (x.1.1, x.2.1)) ?_
    intro x hx
    obtain ⟨hxI, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hxI
    exact Finset.mem_product.mpr ⟨(Finset.mem_sigma.mp h1).1, (Finset.mem_sigma.mp h2).1⟩
  have hc_rich : ∀ gh : DirectIsom × DirectIsom, c gh ≤ (gh.2.mul gh.1.inv).matchesCount Y := by
    intro gh
    rw [← card_matchSet]
    refine Finset.card_le_card_of_injOn (fun x => gh.1.apply x.1.2) ?_ ?_
    · intro x hx
      obtain ⟨hxC, hxgh⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxI, hd⟩ := Finset.mem_filter.mp hxC
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hxI
      have hm1 := mem_matchSet.mp (Finset.mem_sigma.mp h1).2
      have hm2 := mem_matchSet.mp (Finset.mem_sigma.mp h2).2
      have e1 : x.1.1 = gh.1 := congrArg Prod.fst hxgh
      have e2 : x.2.1 = gh.2 := congrArg Prod.snd hxgh
      rw [e1] at hm1
      rw [e2, ← hd] at hm2
      refine mem_matchSet.mpr ⟨hm1.2, ?_⟩
      show (gh.2.mul gh.1.inv).apply (gh.1.apply x.1.2) ∈ Y
      rw [DirectIsom.apply_mul, DirectIsom.apply_inv_left]
      exact hm2.2
    · intro x hx x' hx' heq
      have hy : x.1.2 = x'.1.2 := gh.1.apply_injective heq
      obtain ⟨hxC, hxgh⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxC', hxgh'⟩ := Finset.mem_filter.mp hx'
      have hd : x.1.2 = x.2.2 := (Finset.mem_filter.mp hxC).2
      have hd' : x'.1.2 = x'.2.2 := (Finset.mem_filter.mp hxC').2
      have e1 : x.1.1 = x'.1.1 :=
        (congrArg Prod.fst hxgh).trans (congrArg Prod.fst hxgh').symm
      have e2 : x.2.1 = x'.2.1 :=
        (congrArg Prod.snd hxgh).trans (congrArg Prod.snd hxgh').symm
      exact Prod.ext (Sigma.ext e1 (heq_of_eq hy))
        (Sigma.ext e2 (heq_of_eq (hd.symm.trans (hy.trans hd'))))
  have hc_le : ∀ gh : DirectIsom × DirectIsom, (c gh : ℝ) ≤ Y.card := fun gh => by
    exact_mod_cast (hc_rich gh).trans (matchesCount_le_card _ _)
  let p : DirectIsom × DirectIsom → Prop := fun gh => κ ^ 2 * Y.card / 2 ≤ (c gh : ℝ)
  have hsum := Finset.sum_filter_add_sum_filter_not (S ×ˢ S) p (fun gh => (c gh : ℝ))
  have hCollR : (Coll.card : ℝ) = ∑ gh ∈ S ×ˢ S, (c gh : ℝ) := by
    rw [hColl]; push_cast; rfl
  have hs1 : ∑ gh ∈ (S ×ˢ S).filter p, (c gh : ℝ) ≤ ((S ×ˢ S).filter p).card * Y.card := by
    have := Finset.sum_le_sum (s := (S ×ˢ S).filter p) fun gh _ => hc_le gh
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hs2 : ∑ gh ∈ (S ×ˢ S).filter (fun gh => ¬ p gh), (c gh : ℝ) ≤
      (S.card : ℝ) ^ 2 * (κ ^ 2 * Y.card / 2) := by
    have h1 := Finset.sum_le_sum (s := (S ×ˢ S).filter (fun gh => ¬ p gh))
      (f := fun gh => (c gh : ℝ)) (g := fun _ => κ ^ 2 * Y.card / 2)
      fun gh hgh => le_of_lt (not_le.mp (Finset.mem_filter.mp hgh).2)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (((S ×ˢ S).filter (fun gh => ¬ p gh)).card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have : ((S ×ˢ S).filter (fun gh => ¬ p gh)).card ≤ S.card ^ 2 :=
        calc _ ≤ (S ×ˢ S).card := Finset.card_filter_le _ _
          _ = S.card ^ 2 := by rw [Finset.card_product, sq]
      exact_mod_cast this
    have h3 : (0 : ℝ) ≤ κ ^ 2 * Y.card / 2 := by positivity
    nlinarith
  refine ⟨(S ×ˢ S).filter p, Finset.filter_subset _ _, ?_, ?_⟩
  · have hI2 : (κ * Y.card * S.card) ^ 2 ≤ (I.card : ℝ) ^ 2 := by
      nlinarith [hI, (by positivity : (0 : ℝ) ≤ κ * Y.card * S.card)]
    have hcsR : (I.card : ℝ) ^ 2 ≤ Y.card * Coll.card := by exact_mod_cast hcs
    have hmain : (Y.card : ℝ) ^ 2 * (κ ^ 2 * S.card ^ 2 / 2) ≤
        (Y.card : ℝ) ^ 2 * ((S ×ˢ S).filter p).card := by
      nlinarith
    exact le_of_mul_le_mul_left hmain (by positivity)
  · intro x hx
    have hxc : κ ^ 2 * Y.card / 2 ≤ (c x : ℝ) := (Finset.mem_filter.mp hx).2
    have := hc_rich x
    have hR : (c x : ℝ) ≤ ((x.2.mul x.1.inv).matchesCount Y : ℝ) := by exact_mod_cast this
    linarith

/-- L4: `κ⁸ |S|⁴ ≤ 192 |Y| E(S)` for a `κ`-rich family `S` (`≤ 6` points per circle). -/
theorem grpEnergy_ge {Y : Finset ℝ²}
    (hC : ∀ c r, 0 < r → (Y.filter fun p => dist p c = r).card ≤ 6) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : 4 ≤ κ ^ 2 * Y.card) (S : Finset DirectIsom)
    (hS : ∀ g ∈ S, κ * Y.card ≤ g.matchesCount Y) :
    κ ^ 8 * (S.card : ℝ) ^ 4 ≤ 192 * Y.card * grpEnergy S := by
  have hY : 0 < Y.card := by
    rcases Nat.eq_zero_or_pos Y.card with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hκ; linarith
    · exact h0
  have hN : (0 : ℝ) < Y.card := by exact_mod_cast hY
  obtain ⟨P, hPS, hPcard, hPrich⟩ := exists_rich_pairs hY hκ0 S hS
  let quo : DirectIsom × DirectIsom → DirectIsom := fun x => x.2.mul x.1.inv
  let Q := P.image quo
  have hQ : (Q.card : ℝ) ≤ 12 * Y.card / (κ ^ 2 / 2) ^ 2 := by
    refine card_rich_directIsom_le hC (lam := κ ^ 2 / 2) (by linarith) Q ?_
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact hPrich x hx
  have hcs : P.card ^ 2 ≤ Q.card * ((P ×ˢ P).filter fun x => quo x.1 = quo x.2).card :=
    sq_card_le_card_mul_collisions P Q quo (fun x hx => Finset.mem_image_of_mem _ hx)
  have hE : ((P ×ˢ P).filter fun x => quo x.1 = quo x.2).card ≤ grpEnergy S := by
    unfold grpEnergy
    refine Finset.card_le_card_of_injOn (fun x => (x.1.2, x.2.2, x.1.1, x.2.1)) ?_ ?_
    · intro x hx
      obtain ⟨hxP, hq⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hxP
      obtain ⟨hg, hh⟩ := Finset.mem_product.mp (hPS h1)
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp (hPS h2)
      refine Finset.mem_filter.mpr ⟨?_, inv_mul_eq_of_mul_inv_eq hq⟩
      exact Finset.mem_product.mpr ⟨hh, Finset.mem_product.mpr ⟨hv,
        Finset.mem_product.mpr ⟨hg, hu⟩⟩⟩
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3, h4⟩ := hxy
      exact Prod.ext (Prod.ext h3 h1) (Prod.ext h4 h2)
  have hP2 : (κ ^ 2 * (S.card : ℝ) ^ 2 / 2) ^ 2 ≤ (P.card : ℝ) ^ 2 := by
    nlinarith [hPcard, (by positivity : (0 : ℝ) ≤ κ ^ 2 * (S.card : ℝ) ^ 2 / 2)]
  have hcsR : (P.card : ℝ) ^ 2 ≤ Q.card * ((P ×ˢ P).filter fun x => quo x.1 = quo x.2).card := by
    exact_mod_cast hcs
  have hER : (((P ×ˢ P).filter fun x => quo x.1 = quo x.2).card : ℝ) ≤ grpEnergy S := by
    exact_mod_cast hE
  have hQ' : (Q.card : ℝ) * κ ^ 4 ≤ 48 * Y.card := by
    rw [le_div_iff₀ (by positivity)] at hQ
    nlinarith
  have hE0 : (0 : ℝ) ≤ grpEnergy S := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have h1 : κ ^ 4 * (κ ^ 2 * (S.card : ℝ) ^ 2 / 2) ^ 2 ≤ κ ^ 4 * (Q.card * grpEnergy S) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hP2.trans (hcsR.trans (mul_le_mul_of_nonneg_left hER hQ0))
  have h2 : κ ^ 4 * (Q.card * grpEnergy S) ≤ 48 * Y.card * grpEnergy S := by
    have := mul_le_mul_of_nonneg_right hQ' hE0
    linarith
  have h3 : κ ^ 4 * (κ ^ 2 * (S.card : ℝ) ^ 2 / 2) ^ 2 = κ ^ 8 * (S.card : ℝ) ^ 4 / 4 := by ring
  linarith

/-- L8: a `κ`-rich family with one rotation part `a` gives at least `κ² |F| / 2 - 1` non-zero
translations `v` with `κ² / 2`-rich `translation v` (the quotients `g_j g_i⁻¹`). -/
theorem many_rich_translations_of_vertical {Y : Finset ℝ²} {κ : ℝ} (hκ : 0 < κ) {a : ℂ}
    (F : Finset DirectIsom) (hF : ∀ g ∈ F, g.rot = a)
    (hS : ∀ g ∈ F, κ * Y.card ≤ g.matchesCount Y) :
    ∃ T : Finset ℂ, (κ ^ 2 * F.card / 2 - 1 : ℝ) ≤ T.card ∧ ∀ v ∈ T, v ≠ 0 ∧
      κ ^ 2 / 2 * Y.card ≤ (translation v).matchesCount Y := by
  rcases Nat.eq_zero_or_pos Y.card with hY0 | hY
  · -- `Y = ∅`: richness is vacuous.
    refine ⟨(Finset.range ⌈κ ^ 2 * F.card / 2⌉₊).image fun k : ℕ => ((k + 1 : ℕ) : ℂ), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy), Finset.card_range]
      have := Nat.le_ceil (κ ^ 2 * F.card / 2)
      linarith
    · intro v hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k), ?_⟩
      rw [hY0, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · refine ⟨∅, ?_, fun v hv => absurd hv (Finset.notMem_empty v)⟩
    rw [hFe]; simp
  obtain ⟨P, hPS, hPcard, hPrich⟩ := exists_rich_pairs hY hκ F hS
  -- pigeonhole: some `g₀` has `≥ κ² |F| / 2` partners
  obtain ⟨g₀, hg₀, hfib⟩ : ∃ g₀ ∈ F,
      κ ^ 2 * F.card / 2 ≤ ((P.filter fun x => x.1 = g₀).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hP : P.card = ∑ g ∈ F, (P.filter fun x => x.1 = g).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => (Finset.mem_product.mp (hPS hx)).1)
    have hlt : ∑ g ∈ F, ((P.filter fun x => x.1 = g).card : ℝ) <
        ∑ _g ∈ F, κ ^ 2 * F.card / 2 := Finset.sum_lt_sum_of_nonempty hFne hcon
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hPR : (P.card : ℝ) = ∑ g ∈ F, ((P.filter fun x => x.1 = g).card : ℝ) := by
      rw [hP]; push_cast; rfl
    have : (F.card : ℝ) * (κ ^ 2 * F.card / 2) = κ ^ 2 * (F.card : ℝ) ^ 2 / 2 := by ring
    linarith
  let Fib := P.filter fun x => x.1 = g₀
  let T := (Fib.image fun x => x.2.trans - g₀.trans).erase 0
  have hinj : Set.InjOn (fun x : DirectIsom × DirectIsom => x.2.trans - g₀.trans) Fib := by
    intro x hx y hy hxy
    have hx1 : x.1 = g₀ := (Finset.mem_filter.mp hx).2
    have hy1 : y.1 = g₀ := (Finset.mem_filter.mp hy).2
    have hx2 := (Finset.mem_product.mp (hPS (Finset.mem_filter.mp hx).1)).2
    have hy2 := (Finset.mem_product.mp (hPS (Finset.mem_filter.mp hy).1)).2
    have htr : x.2.trans = y.2.trans := by simpa using hxy
    have hrot : x.2.rot = y.2.rot := (hF _ hx2).trans (hF _ hy2).symm
    exact Prod.ext (hx1.trans hy1.symm) (DirectIsom.ext hrot htr)
  refine ⟨T, ?_, ?_⟩
  · have h1 : Fib.card - 1 ≤ T.card := by
      have := Finset.pred_card_le_card_erase (s := Fib.image fun x => x.2.trans - g₀.trans)
        (a := 0)
      rwa [Finset.card_image_of_injOn hinj] at this
    have h2 : Fib.card ≤ T.card + 1 := by omega
    have h3 : (Fib.card : ℝ) ≤ T.card + 1 := by exact_mod_cast h2
    have h4 : κ ^ 2 * F.card / 2 ≤ (Fib.card : ℝ) := hfib
    linarith
  · intro v hv
    obtain ⟨hv0, hvim⟩ := Finset.mem_erase.mp hv
    refine ⟨hv0, ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hvim
    have hx1 : x.1 = g₀ := (Finset.mem_filter.mp hx).2
    have hxP := (Finset.mem_filter.mp hx).1
    have hx12 := Finset.mem_product.mp (hPS hxP)
    have hrot : x.1.rot = x.2.rot := (hF _ hx12.1).trans (hF _ hx12.2).symm
    have := hPrich x hxP
    rw [mul_inv_eq_translation hrot, hx1] at this
    exact this

end Erdos655.MP
