module

public import Mathlib

@[expose] public section

/-!
# PdZ2: grid blocks, the three-point KST count, the incidence skeleton

Lemmas B9, B14, B15.
Everything here is abstract: a finite linearly ordered parameter set `A`, a relation `Inc` on
`A × A` (points) against `A × A` (curves) and an exceptional set `X`. The geometric inputs
B8 (`curve_chains`), B12 (`triple_mult_le_eight`) and B13 (`card_Xbad_le`, `card_through_le`)
enter `incidence_bound_abs` as the hypotheses `hchain`, `htriple`, `hX`, `hthrough`.

Choice of block count: `r = q ^ 4` with `m ≤ q ^ 5 ≤ 32 m` (so `r ≈ m ^ (4/5)`); this keeps the
whole count in `ℕ` and gives `I ≤ C m ^ (14/5)`.
-/

namespace Erdos655.PdZ2

/-! ## B9: blocks and cells -/

section Blocks

variable {α : Type*} [LinearOrder α]

/-- Block index of `t`: cut the sorted set `A` into `r` consecutive blocks. -/
def blk (A : Finset α) (r : ℕ) (t : α) : ℕ := (A.filter (· < t)).card * r / A.card

lemma blk_mono (A : Finset α) (r : ℕ) {t t' : α} (h : t ≤ t') : blk A r t ≤ blk A r t' := by
  unfold blk
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul _ le_rfl
  apply Finset.card_le_card
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, lt_of_lt_of_le ha.2 h⟩

lemma blk_lt (A : Finset α) {r : ℕ} (hr : 0 < r) {t : α} (ht : t ∈ A) : blk A r t < r := by
  unfold blk
  have hlt : (A.filter (· < t)).card < A.card :=
    Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨t, ht, lt_irrefl t⟩)
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨t, ht⟩
  rw [Nat.div_lt_iff_lt_mul hpos]
  nlinarith

lemma rank_lt (A : Finset α) {t t' : α} (ht : t ∈ A) (h : t < t') :
    (A.filter (· < t)).card < (A.filter (· < t')).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩, fun h' => lt_irrefl t (Finset.mem_filter.mp h').2⟩
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.trans h⟩

/-- B9: each block has at most `|A| / r + 1` elements. -/
lemma card_blk_fiber_le (A : Finset α) {r : ℕ} (hr : 0 < r) (i : ℕ) :
    (A.filter (blk A r · = i)).card ≤ A.card / r + 1 := by
  have hmaps : Set.MapsTo (fun t => (A.filter (· < t)).card) (A.filter (blk A r · = i) : Set α)
      ((Finset.range A.card).filter (fun k => k * r / A.card = i) : Set ℕ) := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨t, ht.1, lt_irrefl t⟩), ht.2⟩
  have hinj : Set.InjOn (fun t => (A.filter (· < t)).card) (A.filter (blk A r · = i) : Set α) := by
    intro t ht t' ht' hEq
    rw [Finset.mem_coe, Finset.mem_filter] at ht ht'
    rcases lt_trichotomy t t' with h | h | h
    · exact absurd hEq (ne_of_lt (rank_lt A ht.1 h))
    · exact h
    · exact absurd hEq (ne_of_gt (rank_lt A ht'.1 h))
  refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans ?_
  set S := (Finset.range A.card).filter (fun k => k * r / A.card = i) with hS
  have hmemS : ∀ k ∈ S, k < A.card ∧ k * r / A.card = i := by
    intro k hk
    rw [hS, Finset.mem_filter, Finset.mem_range] at hk
    exact hk
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe]; simp
  have hsub : S ⊆ Finset.Icc (S.min' hSne) (S.min' hSne + A.card / r) := by
    intro k hk
    have hk0 : S.min' hSne ≤ k := S.min'_le k hk
    have hk' := hmemS k hk
    have hk₀' := hmemS _ (S.min'_mem hSne)
    rw [Finset.mem_Icc]
    refine ⟨hk0, ?_⟩
    have hn0 : 0 < A.card := by omega
    have h1 : i * A.card ≤ S.min' hSne * r := by
      have := Nat.div_mul_le_self (S.min' hSne * r) A.card
      rw [hk₀'.2] at this
      exact this
    have h2 : k * r < (i + 1) * A.card :=
      (Nat.div_lt_iff_lt_mul hn0).mp (lt_of_eq_of_lt hk'.2 (Nat.lt_succ_self i))
    have h3 : A.card < (A.card / r + 1) * r :=
      (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
    by_contra hcon
    have h4 : (S.min' hSne + (A.card / r + 1)) * r ≤ k * r :=
      Nat.mul_le_mul (by omega) le_rfl
    linarith
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  generalize S.min' hSne = k₀
  generalize A.card / r = t
  omega

/-- B9 (referee fix: `0 < r`): a chain meets at most `2 r - 1` cells. -/
lemma chain_cells_le (A : Finset α) {r : ℕ} (hr : 0 < r) {C : Finset (α × α)} (s : Bool)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x.1 < y.1 → if s then x.2 < y.2 else y.2 < x.2)
    (hA : ∀ x ∈ C, x.1 ∈ A ∧ x.2 ∈ A) :
    (C.image fun x => (blk A r x.1, blk A r x.2)).card ≤ 2 * r - 1 := by
  cases s with
  | true =>
    have hcmp : ∀ x ∈ C, ∀ y ∈ C,
        (blk A r x.1 ≤ blk A r y.1 ∧ blk A r x.2 ≤ blk A r y.2) ∨
        (blk A r y.1 ≤ blk A r x.1 ∧ blk A r y.2 ≤ blk A r x.2) := by
      intro x hx y hy
      rcases lt_trichotomy x.1 y.1 with h | h | h
      · have h2 : x.2 < y.2 := by simpa using hC x hx y hy h
        exact Or.inl ⟨blk_mono A r h.le, blk_mono A r h2.le⟩
      · rcases le_total x.2 y.2 with h2 | h2
        · exact Or.inl ⟨le_of_eq (by rw [h]), blk_mono A r h2⟩
        · exact Or.inr ⟨le_of_eq (by rw [h]), blk_mono A r h2⟩
      · have h2 : y.2 < x.2 := by simpa using hC y hy x hx h
        exact Or.inr ⟨blk_mono A r h.le, blk_mono A r h2.le⟩
    refine le_of_le_of_eq (Finset.card_le_card_of_injOn (fun c : ℕ × ℕ => c.1 + c.2) ?_ ?_)
      (Finset.card_range _)
    · intro c hc
      rw [Finset.mem_coe, Finset.mem_image] at hc
      obtain ⟨x, hx, rfl⟩ := hc
      rw [Finset.mem_coe, Finset.mem_range]
      have h1 := blk_lt A hr (hA x hx).1
      have h2 := blk_lt A hr (hA x hx).2
      dsimp only
      omega
    · intro c hc c' hc' hEq
      rw [Finset.mem_coe, Finset.mem_image] at hc hc'
      obtain ⟨x, hx, rfl⟩ := hc
      obtain ⟨y, hy, rfl⟩ := hc'
      dsimp only at hEq
      rcases hcmp x hx y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  | false =>
    have hcmp : ∀ x ∈ C, ∀ y ∈ C,
        (blk A r x.1 ≤ blk A r y.1 ∧ blk A r y.2 ≤ blk A r x.2) ∨
        (blk A r y.1 ≤ blk A r x.1 ∧ blk A r x.2 ≤ blk A r y.2) := by
      intro x hx y hy
      rcases lt_trichotomy x.1 y.1 with h | h | h
      · have h2 : y.2 < x.2 := by simpa using hC x hx y hy h
        exact Or.inl ⟨blk_mono A r h.le, blk_mono A r h2.le⟩
      · rcases le_total x.2 y.2 with h2 | h2
        · exact Or.inr ⟨le_of_eq (by rw [h]), blk_mono A r h2⟩
        · exact Or.inl ⟨le_of_eq (by rw [h]), blk_mono A r h2⟩
      · have h2 : x.2 < y.2 := by simpa using hC y hy x hx h
        exact Or.inr ⟨blk_mono A r h.le, blk_mono A r h2.le⟩
    refine le_of_le_of_eq
      (Finset.card_le_card_of_injOn (fun c : ℕ × ℕ => c.1 + (r - 1 - c.2)) ?_ ?_)
      (Finset.card_range _)
    · intro c hc
      rw [Finset.mem_coe, Finset.mem_image] at hc
      obtain ⟨x, hx, rfl⟩ := hc
      rw [Finset.mem_coe, Finset.mem_range]
      have h1 := blk_lt A hr (hA x hx).1
      have h2 := blk_lt A hr (hA x hx).2
      dsimp only
      omega
    · intro c hc c' hc' hEq
      rw [Finset.mem_coe, Finset.mem_image] at hc hc'
      obtain ⟨x, hx, rfl⟩ := hc
      obtain ⟨y, hy, rfl⟩ := hc'
      dsimp only at hEq
      have hx1 := blk_lt A hr (hA x hx).2
      have hy1 := blk_lt A hr (hA y hy).2
      rcases hcmp x hx y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

/-- The cell of a grid point. -/
def cellOf (A : Finset α) (r : ℕ) (x : α × α) : ℕ × ℕ := (blk A r x.1, blk A r x.2)

/-- One curve meets at most `256 (2 r - 1)` cells, given the 256-chain split of B8. -/
lemma curve_cells_le (A : Finset α) {r : ℕ} (hr : 0 < r) (Inc : α × α → α × α → Prop)
    [∀ a b, Decidable (Inc a b)] (γ : α × α)
    (hch : ∃ (κ : α × α → Fin 16 × Fin 16) (s : Fin 16 × Fin 16 → Bool),
      ∀ x y : α × α, x ∈ A ×ˢ A → y ∈ A ×ˢ A → Inc x γ → Inc y γ → κ x = κ y →
        (x.1 = y.1 → x = y) ∧ (x.1 < y.1 → if s (κ x) then x.2 < y.2 else y.2 < x.2)) :
    (((A ×ˢ A).filter (Inc · γ)).image (cellOf A r)).card ≤ 256 * (2 * r - 1) := by
  obtain ⟨κ, s, hκ⟩ := hch
  have hsub : ((A ×ˢ A).filter (Inc · γ)).image (cellOf A r) ⊆
      (Finset.univ : Finset (Fin 16 × Fin 16)).biUnion
        (fun k => (((A ×ˢ A).filter (Inc · γ)).filter (κ · = k)).image (cellOf A r)) := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    rw [Finset.mem_biUnion]
    exact ⟨κ x, Finset.mem_univ _, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin 16 × Fin 16)),
      ((((A ×ˢ A).filter (Inc · γ)).filter (κ · = k)).image (cellOf A r)).card ≤ 2 * r - 1 := by
    intro k _
    apply chain_cells_le A hr (s k)
    · intro x hx y hy hxy
      rw [Finset.mem_filter, Finset.mem_filter] at hx hy
      have := (hκ x y hx.1.1 hy.1.1 hx.1.2 hy.1.2 (hx.2.trans hy.2.symm)).2 hxy
      rwa [hx.2] at this
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hx
      exact hx.1.1
  refine (Finset.sum_le_sum hk).trans ?_
  simp

end Blocks

/-! ## B14: the three-point KST count -/

section KST

lemma card_filter_prod {β γ : Type*} (s : Finset β) (t : Finset γ) (R : β → γ → Prop)
    [∀ a b, Decidable (R a b)] :
    ((s ×ˢ t).filter fun q => R q.1 q.2).card = ∑ x ∈ s, (t.filter (R x)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Finset.card_filter _ _).symm

lemma six_choose_three (k : ℕ) : 6 * (k + 3).choose 3 = (k + 1) * (k + 2) * (k + 3) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
  have h2 : (k + 3).descFactorial 3 = (k + 3 - 2) * ((k + 3 - 1) * ((k + 3 - 0) * 1)) := rfl
  have h3 : (3 : ℕ).factorial = 6 := rfl
  rw [h3] at h1
  rw [← h1, h2, show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega, Nat.sub_zero]
  ring

lemma six_choose_three_le (p : ℕ) : 6 * p.choose 3 ≤ p ^ 3 := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose p 3
  have h2 := Nat.descFactorial_le_pow p 3
  have h3 : (3 : ℕ).factorial = 6 := rfl
  rw [h3] at h1
  calc 6 * p.choose 3 = p.descFactorial 3 := h1.symm
    _ ≤ p ^ 3 := h2

/-- B14: if any three distinct points of `P` lie on at most `M` common curves of `Γ`, then
`(I - 2|Γ|)³ ≤ M |P|³ |Γ|²`. -/
lemma kst3 {α β : Type*} (P : Finset α) (Γ : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)]
    (M : ℕ) (hM : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
      (Γ.filter fun γ => R x γ ∧ R y γ ∧ R z γ).card ≤ M) :
    (((P ×ˢ Γ).filter fun q => R q.1 q.2).card - 2 * (Γ.card : ℝ)) ^ 3
      ≤ M * (P.card : ℝ) ^ 3 * (Γ.card : ℝ) ^ 2 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : β → ℕ, ∀ γ, (P.filter (R · γ)).card = d γ := ⟨_, fun _ => rfl⟩
  have hI : ((P ×ˢ Γ).filter fun q => R q.1 q.2).card = ∑ γ ∈ Γ, d γ := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← hd γ]
    exact (Finset.card_filter _ _).symm
  have hchoose : ∑ γ ∈ Γ, (d γ).choose 3 ≤ M * P.card.choose 3 := by
    have h1 : ∀ γ ∈ Γ, (d γ).choose 3 =
        ((P.powersetCard 3).filter (fun T => ∀ x ∈ T, R x γ)).card := by
      intro γ _
      rw [← hd γ, ← Finset.card_powersetCard]
      congr 1
      ext T
      simp only [Finset.mem_powersetCard, Finset.mem_filter]
      constructor
      · rintro ⟨h, hc⟩
        exact ⟨⟨fun x hx => (Finset.mem_filter.mp (h hx)).1, hc⟩,
          fun x hx => (Finset.mem_filter.mp (h hx)).2⟩
      · rintro ⟨⟨h, hc⟩, h'⟩
        exact ⟨fun x hx => Finset.mem_filter.mpr ⟨h hx, h' x hx⟩, hc⟩
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ γ ∈ Γ, ((P.powersetCard 3).filter (fun T => ∀ x ∈ T, R x γ)).card =
        ∑ T ∈ P.powersetCard 3, (Γ.filter (fun γ => ∀ x ∈ T, R x γ)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h2]
    calc ∑ T ∈ P.powersetCard 3, (Γ.filter (fun γ => ∀ x ∈ T, R x γ)).card
        ≤ ∑ T ∈ P.powersetCard 3, M := by
          apply Finset.sum_le_sum
          intro T hT
          rw [Finset.mem_powersetCard] at hT
          obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT.2
          have hx : x ∈ P := hT.1 (by simp)
          have hy : y ∈ P := hT.1 (by simp)
          have hz : z ∈ P := hT.1 (by simp)
          refine le_trans (Finset.card_le_card ?_) (hM x hx y hy z hz hxy hxz hyz)
          intro γ hγ
          rw [Finset.mem_filter] at hγ ⊢
          exact ⟨hγ.1, hγ.2 x (by simp), hγ.2 y (by simp), hγ.2 z (by simp)⟩
      _ = M * P.card.choose 3 := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]
  have hIR : (((((P ×ˢ Γ).filter fun q => R q.1 q.2).card : ℕ) : ℝ) - 2 * (Γ.card : ℝ)) =
      ∑ γ ∈ Γ, ((d γ : ℝ) - 2) := by
    rw [hI]
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hIR]
  have hRHS : 0 ≤ (M : ℝ) * (P.card : ℝ) ^ 3 * (Γ.card : ℝ) ^ 2 := by positivity
  rcases le_or_gt (∑ γ ∈ Γ, ((d γ : ℝ) - 2)) 0 with hneg | hpos
  · have : (∑ γ ∈ Γ, ((d γ : ℝ) - 2)) ^ 3 ≤ 0 := by
      nlinarith [sq_nonneg (∑ γ ∈ Γ, ((d γ : ℝ) - 2))]
    linarith
  obtain ⟨e, he⟩ : ∃ e : β → ℝ, ∀ γ, e γ = max ((d γ : ℝ) - 2) 0 := ⟨_, fun _ => rfl⟩
  have he0 : ∀ γ ∈ Γ, 0 ≤ e γ := fun γ _ => by rw [he]; exact le_max_right _ _
  have hle : ∑ γ ∈ Γ, ((d γ : ℝ) - 2) ≤ ∑ γ ∈ Γ, e γ :=
    Finset.sum_le_sum fun γ _ => by rw [he]; exact le_max_left _ _
  have he3 : ∀ γ ∈ Γ, e γ ^ 3 ≤ 6 * (((d γ).choose 3 : ℕ) : ℝ) := by
    intro γ _
    rw [he]
    rcases Nat.lt_or_ge (d γ) 3 with h | h
    · have h' : (d γ : ℝ) ≤ 2 := by exact_mod_cast (by omega : d γ ≤ 2)
      rw [max_eq_right (by linarith)]
      calc (0 : ℝ) ^ 3 = 0 := by norm_num
        _ ≤ _ := by positivity
    · obtain ⟨k, hk⟩ : ∃ k, d γ = k + 3 := ⟨d γ - 3, by omega⟩
      rw [hk]
      have hcast : (6 : ℝ) * (((k + 3).choose 3 : ℕ) : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
        exact_mod_cast six_choose_three k
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [hcast, max_eq_left (by push_cast; linarith)]
      push_cast
      nlinarith [sq_nonneg (k : ℝ)]
  have hpm : (∑ γ ∈ Γ, e γ) ^ 3 ≤ (Γ.card : ℝ) ^ 2 * ∑ γ ∈ Γ, e γ ^ 3 := by
    rcases Nat.eq_zero_or_pos Γ.card with h0 | hpos'
    · have hΓ : Γ = ∅ := Finset.card_eq_zero.mp h0
      subst hΓ
      simp
    · have := pow_sum_div_card_le_sum_pow (n := 2) he0
      have hc : (0 : ℝ) < (Γ.card : ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ hc] at this
      calc (∑ γ ∈ Γ, e γ) ^ 3 ≤ (∑ γ ∈ Γ, e γ ^ 3) * (Γ.card : ℝ) ^ 2 := this
        _ = _ := mul_comm _ _
  have hsum3 : ∑ γ ∈ Γ, e γ ^ 3 ≤ 6 * ((M * P.card.choose 3 : ℕ) : ℝ) := by
    calc ∑ γ ∈ Γ, e γ ^ 3 ≤ ∑ γ ∈ Γ, 6 * (((d γ).choose 3 : ℕ) : ℝ) := Finset.sum_le_sum he3
      _ = 6 * ((∑ γ ∈ Γ, (d γ).choose 3 : ℕ) : ℝ) := by rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ 6 * ((M * P.card.choose 3 : ℕ) : ℝ) := by
          have : ((∑ γ ∈ Γ, (d γ).choose 3 : ℕ) : ℝ) ≤ ((M * P.card.choose 3 : ℕ) : ℝ) := by
            exact_mod_cast hchoose
          linarith
  have hp3R : (6 : ℝ) * ((P.card.choose 3 : ℕ) : ℝ) ≤ (P.card : ℝ) ^ 3 := by
    exact_mod_cast six_choose_three_le P.card
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc (∑ γ ∈ Γ, ((d γ : ℝ) - 2)) ^ 3 ≤ (∑ γ ∈ Γ, e γ) ^ 3 := pow_le_pow_left₀ hpos.le hle 3
    _ ≤ (Γ.card : ℝ) ^ 2 * ∑ γ ∈ Γ, e γ ^ 3 := hpm
    _ ≤ (Γ.card : ℝ) ^ 2 * (6 * ((M * P.card.choose 3 : ℕ) : ℝ)) := by gcongr
    _ = (Γ.card : ℝ) ^ 2 * ((M : ℝ) * (6 * ((P.card.choose 3 : ℕ) : ℝ))) := by push_cast; ring
    _ ≤ (Γ.card : ℝ) ^ 2 * ((M : ℝ) * (P.card : ℝ) ^ 3) := by gcongr
    _ = (M : ℝ) * (P.card : ℝ) ^ 3 * (Γ.card : ℝ) ^ 2 := by ring

/-- From `e³ ≤ β³ g²` (AM-GM on `g, g, β³`): `3 e ≤ 2 g + β³`. -/
lemma three_mul_le_of_cube_le {e g β : ℝ} (hg : 0 ≤ g) (hβ : 0 < β)
    (h : e ^ 3 ≤ β ^ 3 * g ^ 2) : 3 * e ≤ 2 * g + β ^ 3 := by
  by_contra hcon
  have hy : 0 < β ^ 3 := pow_pos hβ 3
  have hlt : 2 * g + β ^ 3 < 3 * e := not_le.mp hcon
  have h1 : (2 * g + β ^ 3) ^ 3 < (3 * e) ^ 3 :=
    pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
  have h8 : (0 : ℝ) ≤ 8 * g + β ^ 3 := by linarith
  have h2 : 27 * β ^ 3 * g ^ 2 ≤ (2 * g + β ^ 3) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (g - β ^ 3)) h8]
  linarith

end KST

/-! ## B15 skeleton: the incidence bound from B8, B12, B13 as hypotheses -/

section Incidence

variable {α : Type*} [LinearOrder α]

/-- Points of `P` in cell `c`. -/
def cellPts (A : Finset α) (r : ℕ) (P : Finset (α × α)) (c : ℕ × ℕ) : Finset (α × α) :=
  P.filter (cellOf A r · = c)

/-- Curves of `A × A` through a point of `P` in cell `c`. -/
def cellCurves (A : Finset α) (r : ℕ) (P : Finset (α × α)) (Inc : α × α → α × α → Prop)
    [∀ a b, Decidable (Inc a b)] (c : ℕ × ℕ) : Finset (α × α) :=
  (A ×ˢ A).filter (fun γ => ∃ x ∈ cellPts A r P c, Inc x γ)

lemma inc_le_bad_add_good (A : Finset α) (Inc : α × α → α × α → Prop)
    [∀ a b, Decidable (Inc a b)] (X : Finset (α × α))
    (hthrough : ∀ x ∈ A ×ˢ A, ((A ×ˢ A).filter (Inc x)).card ≤ 4 * A.card) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => Inc q.1 q.2).card ≤
      X.card * (4 * A.card) + (((A ×ˢ A \ X) ×ˢ (A ×ˢ A)).filter fun q => Inc q.1 q.2).card := by
  have hsub : ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => Inc q.1 q.2) ⊆
      (((A ×ˢ A) ∩ X) ×ˢ (A ×ˢ A)).filter (fun q => Inc q.1 q.2) ∪
      ((A ×ˢ A \ X) ×ˢ (A ×ˢ A)).filter (fun q => Inc q.1 q.2) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff] at hq ⊢
    by_cases hX : q.1 ∈ X <;> tauto
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  gcongr
  rw [card_filter_prod (A ×ˢ A ∩ X) (A ×ˢ A) Inc]
  calc ∑ x ∈ A ×ˢ A ∩ X, ((A ×ˢ A).filter (Inc x)).card
      ≤ ∑ x ∈ A ×ˢ A ∩ X, 4 * A.card :=
        Finset.sum_le_sum fun x hx => hthrough x (Finset.mem_inter.mp hx).1
    _ = (A ×ˢ A ∩ X).card * (4 * A.card) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ X.card * (4 * A.card) :=
        Nat.mul_le_mul (Finset.card_le_card Finset.inter_subset_right) le_rfl

lemma good_le_sum_cells (A : Finset α) {r : ℕ} (hr : 0 < r) (Inc : α × α → α × α → Prop)
    [∀ a b, Decidable (Inc a b)] (P : Finset (α × α)) (hP : P ⊆ A ×ˢ A) :
    ((P ×ˢ (A ×ˢ A)).filter fun q => Inc q.1 q.2).card ≤
      ∑ c ∈ Finset.range r ×ˢ Finset.range r,
        ((cellPts A r P c ×ˢ cellCurves A r P Inc c).filter fun q => Inc q.1 q.2).card := by
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro q hq
  rw [Finset.mem_filter, Finset.mem_product] at hq
  rw [Finset.mem_biUnion]
  have hx : q.1 ∈ A ×ˢ A := hP hq.1.1
  rw [Finset.mem_product] at hx
  have hxc : q.1 ∈ cellPts A r P (cellOf A r q.1) := Finset.mem_filter.mpr ⟨hq.1.1, rfl⟩
  refine ⟨cellOf A r q.1, ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨blk_lt A hr hx.1, blk_lt A hr hx.2⟩
  · rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hxc, Finset.mem_filter.mpr ⟨hq.1.2, q.1, hxc, hq.2⟩⟩, hq.2⟩

lemma cell_bound (A : Finset α) {r : ℕ} (hr : 0 < r) (Inc : α × α → α × α → Prop)
    [∀ a b, Decidable (Inc a b)] (X : Finset (α × α))
    (htriple : ∀ x y z : α × α, x ∈ A ×ˢ A \ X → y ∈ A ×ˢ A \ X → z ∈ A ×ˢ A \ X →
      x ≠ y → x ≠ z → y ≠ z →
        ((A ×ˢ A).filter fun γ => Inc x γ ∧ Inc y γ ∧ Inc z γ).card ≤ 8)
    (c : ℕ × ℕ) :
    3 * ((cellPts A r (A ×ˢ A \ X) c ×ˢ cellCurves A r (A ×ˢ A \ X) Inc c).filter
        fun q => Inc q.1 q.2).card
      ≤ 8 * (cellCurves A r (A ×ˢ A \ X) Inc c).card + 8 * (A.card / r + 1) ^ 6 := by
  have hPmem : ∀ x ∈ cellPts A r (A ×ˢ A \ X) c, x ∈ A ×ˢ A \ X :=
    fun x hx => (Finset.mem_filter.mp hx).1
  have hk := kst3 (cellPts A r (A ×ˢ A \ X) c) (cellCurves A r (A ×ˢ A \ X) Inc c) Inc 8 (by
    intro x hx y hy z hz hxy hxz hyz
    refine le_trans (Finset.card_le_card ?_)
      (htriple x y z (hPmem x hx) (hPmem y hy) (hPmem z hz) hxy hxz hyz)
    intro γ hγ
    rw [Finset.mem_filter] at hγ ⊢
    exact ⟨(Finset.mem_filter.mp hγ.1).1, hγ.2⟩)
  have hPcard : (cellPts A r (A ×ˢ A \ X) c).card ≤ (A.card / r + 1) ^ 2 := by
    have hsub : cellPts A r (A ×ˢ A \ X) c ⊆
        (A.filter (blk A r · = c.1)) ×ˢ (A.filter (blk A r · = c.2)) := by
      intro x hx
      rw [cellPts, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product] at hx
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      obtain ⟨⟨⟨h1, h2⟩, _⟩, hc⟩ := hx
      subst hc
      exact ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩⟩
    calc (cellPts A r (A ×ˢ A \ X) c).card
        ≤ ((A.filter (blk A r · = c.1)) ×ˢ (A.filter (blk A r · = c.2))).card :=
          Finset.card_le_card hsub
      _ = (A.filter (blk A r · = c.1)).card * (A.filter (blk A r · = c.2)).card :=
          Finset.card_product _ _
      _ ≤ (A.card / r + 1) * (A.card / r + 1) :=
          Nat.mul_le_mul (card_blk_fiber_le A hr _) (card_blk_fiber_le A hr _)
      _ = (A.card / r + 1) ^ 2 := (sq _).symm
  set I := ((cellPts A r (A ×ˢ A \ X) c ×ˢ cellCurves A r (A ×ˢ A \ X) Inc c).filter
    fun q => Inc q.1 q.2).card with hIdef
  set g := (cellCurves A r (A ×ˢ A \ X) Inc c).card with hgdef
  set p := (cellPts A r (A ×ˢ A \ X) c).card with hpdef
  set b := A.card / r + 1 with hbdef
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast Nat.le_add_left 1 _
  have hcube : ((I : ℝ) - 2 * g) ^ 3 ≤ (2 * (b : ℝ) ^ 2) ^ 3 * (g : ℝ) ^ 2 := by
    have hp' : (p : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast hPcard
    calc ((I : ℝ) - 2 * g) ^ 3 ≤ ((8 : ℕ) : ℝ) * (p : ℝ) ^ 3 * (g : ℝ) ^ 2 := hk
      _ ≤ ((8 : ℕ) : ℝ) * ((b : ℝ) ^ 2) ^ 3 * (g : ℝ) ^ 2 := by gcongr
      _ = (2 * (b : ℝ) ^ 2) ^ 3 * (g : ℝ) ^ 2 := by push_cast; ring
  have hβ : (0 : ℝ) < 2 * (b : ℝ) ^ 2 := mul_pos two_pos (pow_pos (by linarith) 2)
  have h3 := three_mul_le_of_cube_le (Nat.cast_nonneg g) hβ hcube
  have hR : 3 * (I : ℝ) ≤ 8 * (g : ℝ) + 8 * (b : ℝ) ^ 6 := by linarith [h3]
  exact_mod_cast hR

lemma sum_cellCurves_le (A : Finset α) {r : ℕ} (hr : 0 < r) (Inc : α × α → α × α → Prop)
    [∀ a b, Decidable (Inc a b)] (P : Finset (α × α)) (hP : P ⊆ A ×ˢ A)
    (hchain : ∀ γ ∈ A ×ˢ A, ∃ (κ : α × α → Fin 16 × Fin 16) (s : Fin 16 × Fin 16 → Bool),
      ∀ x y : α × α, x ∈ A ×ˢ A → y ∈ A ×ˢ A → Inc x γ → Inc y γ → κ x = κ y →
        (x.1 = y.1 → x = y) ∧ (x.1 < y.1 → if s (κ x) then x.2 < y.2 else y.2 < x.2)) :
    ∑ c ∈ Finset.range r ×ˢ Finset.range r, (cellCurves A r P Inc c).card
      ≤ A.card ^ 2 * (256 * (2 * r - 1)) := by
  have hdc : ∑ c ∈ Finset.range r ×ˢ Finset.range r, (cellCurves A r P Inc c).card =
      ∑ γ ∈ A ×ˢ A, ((Finset.range r ×ˢ Finset.range r).filter
        (fun c => ∃ x ∈ cellPts A r P c, Inc x γ)).card := by
    simp only [cellCurves, Finset.card_filter]
    exact Finset.sum_comm
  rw [hdc]
  calc ∑ γ ∈ A ×ˢ A, ((Finset.range r ×ˢ Finset.range r).filter
        (fun c => ∃ x ∈ cellPts A r P c, Inc x γ)).card
      ≤ ∑ γ ∈ A ×ˢ A, 256 * (2 * r - 1) := by
        apply Finset.sum_le_sum
        intro γ hγ
        refine le_trans (Finset.card_le_card ?_) (curve_cells_le A hr Inc γ (hchain γ hγ))
        intro c hc
        rw [Finset.mem_filter] at hc
        obtain ⟨x, hx, hxγ⟩ := hc.2
        rw [cellPts, Finset.mem_filter] at hx
        rw [Finset.mem_image]
        exact ⟨x, Finset.mem_filter.mpr ⟨hP hx.1, hxγ⟩, hx.2⟩
    _ = A.card ^ 2 * (256 * (2 * r - 1)) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, sq]

/-- B15 skeleton for a general block count `r` (all in `ℕ`). -/
theorem inc_le_general (A : Finset α) {r : ℕ} (hr : 0 < r) (Inc : α × α → α × α → Prop)
    [∀ a b, Decidable (Inc a b)] (X : Finset (α × α))
    (hX : X.card ≤ 8 * A.card)
    (hthrough : ∀ x ∈ A ×ˢ A, ((A ×ˢ A).filter (Inc x)).card ≤ 4 * A.card)
    (htriple : ∀ x y z : α × α, x ∈ A ×ˢ A \ X → y ∈ A ×ˢ A \ X → z ∈ A ×ˢ A \ X →
      x ≠ y → x ≠ z → y ≠ z →
        ((A ×ˢ A).filter fun γ => Inc x γ ∧ Inc y γ ∧ Inc z γ).card ≤ 8)
    (hchain : ∀ γ ∈ A ×ˢ A, ∃ (κ : α × α → Fin 16 × Fin 16) (s : Fin 16 × Fin 16 → Bool),
      ∀ x y : α × α, x ∈ A ×ˢ A → y ∈ A ×ˢ A → Inc x γ → Inc y γ → κ x = κ y →
        (x.1 = y.1 → x = y) ∧ (x.1 < y.1 → if s (κ x) then x.2 < y.2 else y.2 < x.2)) :
    3 * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => Inc q.1 q.2).card ≤
      96 * A.card ^ 2 + 4096 * r * A.card ^ 2 + 8 * r ^ 2 * (A.card / r + 1) ^ 6 := by
  have hP : A ×ˢ A \ X ⊆ A ×ˢ A := Finset.sdiff_subset
  have h1 := inc_le_bad_add_good A Inc X hthrough
  have h2 := good_le_sum_cells A hr Inc (A ×ˢ A \ X) hP
  have h4 := sum_cellCurves_le A hr Inc (A ×ˢ A \ X) hP hchain
  have h5 : 3 * ∑ c ∈ Finset.range r ×ˢ Finset.range r,
      ((cellPts A r (A ×ˢ A \ X) c ×ˢ cellCurves A r (A ×ˢ A \ X) Inc c).filter
        fun q => Inc q.1 q.2).card ≤
      8 * ∑ c ∈ Finset.range r ×ˢ Finset.range r, (cellCurves A r (A ×ˢ A \ X) Inc c).card +
        r ^ 2 * (8 * (A.card / r + 1) ^ 6) := by
    rw [Finset.mul_sum]
    calc ∑ c ∈ Finset.range r ×ˢ Finset.range r,
          3 * ((cellPts A r (A ×ˢ A \ X) c ×ˢ cellCurves A r (A ×ˢ A \ X) Inc c).filter
            fun q => Inc q.1 q.2).card
        ≤ ∑ c ∈ Finset.range r ×ˢ Finset.range r,
          (8 * (cellCurves A r (A ×ˢ A \ X) Inc c).card + 8 * (A.card / r + 1) ^ 6) :=
          Finset.sum_le_sum fun c _ => cell_bound A hr Inc X htriple c
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_product,
            Finset.card_range, Finset.mul_sum]
          ring
  have hXm : X.card * (4 * A.card) ≤ 32 * A.card ^ 2 := by
    calc X.card * (4 * A.card) ≤ (8 * A.card) * (4 * A.card) := Nat.mul_le_mul hX le_rfl
      _ = 32 * A.card ^ 2 := by ring
  have hr1 : A.card ^ 2 * (256 * (2 * r - 1)) ≤ 512 * r * A.card ^ 2 := by
    have : 256 * (2 * r - 1) ≤ 512 * r := by omega
    calc A.card ^ 2 * (256 * (2 * r - 1)) ≤ A.card ^ 2 * (512 * r) := Nat.mul_le_mul le_rfl this
      _ = 512 * r * A.card ^ 2 := by ring
  linarith

/-- `m ≤ q⁵ ≤ 32 m` for some `q ≥ 1`. -/
lemma exists_fifth_root {m : ℕ} (hm : 1 ≤ m) : ∃ q : ℕ, 1 ≤ q ∧ m ≤ q ^ 5 ∧ q ^ 5 ≤ 32 * m := by
  have hex : ∃ q : ℕ, m ≤ q ^ 5 := ⟨m, by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 5 := Nat.pow_le_pow_right hm (by norm_num)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · have := Nat.find_spec hex
      rw [h] at this
      norm_num at this
      omega
    · exact h
  · rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · have : Nat.find hex ^ 5 ≤ 1 := by
        calc Nat.find hex ^ 5 ≤ 1 ^ 5 := Nat.pow_le_pow_left (by omega) 5
          _ = 1 := one_pow 5
      linarith
    · have hmin : ¬ m ≤ (Nat.find hex - 1) ^ 5 := Nat.find_min hex (by omega)
      have h2 : Nat.find hex ^ 5 ≤ (2 * (Nat.find hex - 1)) ^ 5 :=
        Nat.pow_le_pow_left (by omega) 5
      rw [mul_pow] at h2
      norm_num at h2
      have h3 := not_le.mp hmin
      linarith

/-- B15 skeleton (constant uniform): `I ≤ 6·10⁶ · m^{14/5}`, with B8 (`hchain`), B12 (`htriple`)
and B13 (`hX`, `hthrough`) as hypotheses. -/
theorem incidence_bound_abs (A : Finset α) (Inc : α × α → α × α → Prop)
    [∀ a b, Decidable (Inc a b)] (X : Finset (α × α)) (hA2 : 2 ≤ A.card)
    (hX : X.card ≤ 8 * A.card)
    (hthrough : ∀ x ∈ A ×ˢ A, ((A ×ˢ A).filter (Inc x)).card ≤ 4 * A.card)
    (htriple : ∀ x y z : α × α, x ∈ A ×ˢ A \ X → y ∈ A ×ˢ A \ X → z ∈ A ×ˢ A \ X →
      x ≠ y → x ≠ z → y ≠ z →
        ((A ×ˢ A).filter fun γ => Inc x γ ∧ Inc y γ ∧ Inc z γ).card ≤ 8)
    (hchain : ∀ γ ∈ A ×ˢ A, ∃ (κ : α × α → Fin 16 × Fin 16) (s : Fin 16 × Fin 16 → Bool),
      ∀ x y : α × α, x ∈ A ×ˢ A → y ∈ A ×ˢ A → Inc x γ → Inc y γ → κ x = κ y →
        (x.1 = y.1 → x = y) ∧ (x.1 < y.1 → if s (κ x) then x.2 < y.2 else y.2 < x.2)) :
    ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => Inc q.1 q.2).card : ℝ) ≤
      6000000 * (A.card : ℝ) ^ ((14 : ℝ) / 5) := by
  obtain ⟨q, hq1, hmq, hqm⟩ := exists_fifth_root (m := A.card) (by omega)
  have hq0 : 0 < q := by omega
  have hr : 0 < q ^ 4 := pow_pos hq0 4
  have hmain := inc_le_general A hr Inc X hX hthrough htriple hchain
  have hb : A.card / q ^ 4 + 1 ≤ 2 * q := by
    have : A.card / q ^ 4 ≤ q := Nat.div_le_of_le_mul (by
      calc A.card ≤ q ^ 5 := hmq
        _ = q ^ 4 * q := by ring)
    omega
  set I := (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => Inc q.1 q.2).card with hIdef
  set b := A.card / q ^ 4 + 1 with hbdef
  set m := A.card with hmdef
  have hmainR : 3 * (I : ℝ) ≤ 96 * (m : ℝ) ^ 2 + 4096 * (q : ℝ) ^ 4 * (m : ℝ) ^ 2 +
      8 * ((q : ℝ) ^ 4) ^ 2 * (b : ℝ) ^ 6 := by
    exact_mod_cast hmain
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hbR : (b : ℝ) ≤ 2 * q := by exact_mod_cast hb
  have hb6 : (b : ℝ) ^ 6 ≤ (2 * (q : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbR 6
  have hq5 : (q : ℝ) ^ 5 ≤ 32 * m := by exact_mod_cast hqm
  have hq10 : (q : ℝ) ^ 10 ≤ 1024 * (m : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hq5 2
    calc (q : ℝ) ^ 10 = ((q : ℝ) ^ 5) ^ 2 := by ring
      _ ≤ (32 * (m : ℝ)) ^ 2 := h
      _ = 1024 * (m : ℝ) ^ 2 := by ring
  have hq4 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := one_le_pow₀ hq1R
  have hq8 : (0 : ℝ) ≤ ((q : ℝ) ^ 4) ^ 2 := by positivity
  have hA : 8 * ((q : ℝ) ^ 4) ^ 2 * (b : ℝ) ^ 6 ≤ 8 * ((q : ℝ) ^ 4) ^ 2 * (2 * (q : ℝ)) ^ 6 := by
    gcongr
  have hB : (q : ℝ) ^ 4 * (q : ℝ) ^ 10 ≤ (q : ℝ) ^ 4 * (1024 * (m : ℝ) ^ 2) := by
    gcongr
  have hC : (m : ℝ) ^ 2 ≤ (q : ℝ) ^ 4 * (m : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hq4
  have hIq : (I : ℝ) ≤ 176160 * (q : ℝ) ^ 4 * (m : ℝ) ^ 2 := by
    linarith
  -- q⁴ ≤ 32 m^{4/5}
  have hmpos : (0 : ℝ) < m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hA2
    linarith
  have hq4m : (q : ℝ) ^ 4 ≤ 32 * (m : ℝ) ^ ((4 : ℝ) / 5) := by
    have e1 : (q : ℝ) ^ 4 = ((q : ℝ) ^ 5) ^ ((4 : ℝ) / 5) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q)]
      rw [show ((5 : ℕ) : ℝ) * ((4 : ℝ) / 5) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e1]
    calc ((q : ℝ) ^ 5) ^ ((4 : ℝ) / 5) ≤ (32 * (m : ℝ)) ^ ((4 : ℝ) / 5) :=
          Real.rpow_le_rpow (by positivity) hq5 (by norm_num)
      _ = (32 : ℝ) ^ ((4 : ℝ) / 5) * (m : ℝ) ^ ((4 : ℝ) / 5) :=
          Real.mul_rpow (by norm_num) hm0
      _ ≤ 32 * (m : ℝ) ^ ((4 : ℝ) / 5) := by
          have h32 : (32 : ℝ) ^ ((4 : ℝ) / 5) ≤ 32 := by
            calc (32 : ℝ) ^ ((4 : ℝ) / 5) ≤ (32 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 32 := Real.rpow_one 32
          have : (0 : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 5) := Real.rpow_nonneg hm0 _
          exact mul_le_mul_of_nonneg_right h32 this
  have hexp : (m : ℝ) ^ 2 * (m : ℝ) ^ ((4 : ℝ) / 5) = (m : ℝ) ^ ((14 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hmpos]
    norm_num
  have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  calc (I : ℝ) ≤ 176160 * (q : ℝ) ^ 4 * (m : ℝ) ^ 2 := hIq
    _ ≤ 176160 * (32 * (m : ℝ) ^ ((4 : ℝ) / 5)) * (m : ℝ) ^ 2 := by gcongr
    _ = 5637120 * ((m : ℝ) ^ 2 * (m : ℝ) ^ ((4 : ℝ) / 5)) := by ring
    _ = 5637120 * (m : ℝ) ^ ((14 : ℝ) / 5) := by rw [hexp]
    _ ≤ 6000000 * (m : ℝ) ^ ((14 : ℝ) / 5) := by
        have : (0 : ℝ) ≤ (m : ℝ) ^ ((14 : ℝ) / 5) := Real.rpow_nonneg hm0 _
        linarith

end Incidence

end Erdos655.PdZ2
