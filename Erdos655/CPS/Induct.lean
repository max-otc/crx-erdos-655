module

public import Erdos655.CPS.Count
public import Erdos655.CPS.Sample
public import Erdos655.CPS.Glue

@[expose] public section

/-!
# CPS L12: the Guth–Katz induction

`cps_bound`: for a finite family `ℒ` of `m` lines in `ℝ³` with at most `s` lines in any plane and
in any regulus, a set `P` of points each on at least two lines of `ℒ` has
`|P| ≤ 10⁵ (m √m + s m)`. `gk_two_rich` (L12, Guth–Katz Theorem 2.10 form) follows with
`K = 2 × 10⁵`.

The key lemma L10 enters as the hypothesis `hL10 : FewRichLines` (blueprint statement
`few_rich_lines`, quantified over `P` and `ℒ`).

The geometry runs over a field `𝕜` of characteristic zero (`cps_boundK`, `gk_two_richK` from
`FewRichLinesK 𝕜`); the counts stay in `ℝ`. `cps_bound` and `gk_two_rich` are the real instances.
The section *Shared statements* holds the statements of the complex layer (blueprint §3).

Proof (strong induction on `m`, Guth–Katz §3 with de Zeeuw's least-index partition):
1. `exists_stable`: a subfamily `𝒜` maximising `|P_𝒜| - t |𝒜|` (`P_𝒜` = points of `P` on two
   lines of `𝒜`) loses at most `t m` points, and every line of `𝒜` holds `≥ t` points of `P_𝒜`.
   Here `t = 75000 √m`.
2. `degree_reduction`: L11 with `ρ = 1/7500`, `N = √m`, then L2 with `D = ⌊√m / 25⌋`: a nonzero
   `Q`, `deg Q ≤ √m / 25`, vanishing on all lines of `𝒜` but `≤ √m / 2` of them (L1).
3. `component_bound`: factor `Q` (`UniqueFactorizationMonoid.factors`), give each line the least
   factor index whose zero set holds it. Mixed points: `≤ deg Q` per line (L1). Plane and regulus
   classes: `≤ s` lines each. Other classes: L10 leaves `≤ 32 deg Q` points per non-rich line and
   a set `E` of `≤ 150 deg² Q ≤ m / 4` rich lines.
4. Induction on `E` (same `s`); the constants close with `C = 10⁵`.
-/

open Finset

namespace Erdos655.CPS

open scoped Classical

local notation "ℝ³" => Fin 3 → ℝ
local notation "Ln3" => AffineSubspace ℝ (Fin 3 → ℝ)

/-! ### The L10 statement -/

/-- `richOn ℒ L`: the number of points of `L` that lie on another line of `ℒ`. -/
noncomputable def richOn {𝕜 : Type*} [Field 𝕜] (ℒ : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜)))
    (L : AffineSubspace 𝕜 (Fin 3 → 𝕜)) : ℕ :=
  Set.ncard {p : Fin 3 → 𝕜 | p ∈ L ∧ ∃ L' ∈ ℒ, L' ≠ L ∧ p ∈ L'}

/-- **CPS L10** (blueprint §3, `few_rich_lines`), quantified over `P` and `ℒ`: in the zero set of
an irreducible `P` that is neither a plane (`deg P = 1`) nor a regulus, at most `150 d²` lines of
a family `ℒ` of lines in `Z P` carry more than `32 d` points on other lines of `ℒ`. -/
def FewRichLines : Prop :=
  ∀ P : MvPolynomial (Fin 3) ℝ, Irreducible P → P.totalDegree ≠ 1 →
    (¬ ∃ R : Set ℝ³, IsRegulus R ∧ zeroSet P = R) →
    ∀ ℒ : Finset Ln3, (∀ L ∈ ℒ, IsLine3D L ∧ (L : Set ℝ³) ⊆ zeroSet P) →
      (ℒ.filter fun L => 32 * P.totalDegree < richOn ℒ L).card ≤ 150 * P.totalDegree ^ 2

/-! ### Shared statements over a field (blueprint §3) -/

section Shared

variable {𝕜 : Type*} [Field 𝕜]

/-- **CPS L10 over a field** (`FewRichLines` is `FewRichLinesK ℝ`, `fewRichLines_iff`). -/
def FewRichLinesK (𝕜 : Type*) [Field 𝕜] : Prop :=
  ∀ P : MvPolynomial (Fin 3) 𝕜, Irreducible P → P.totalDegree ≠ 1 →
    (¬ ∃ R : Set (Fin 3 → 𝕜), IsRegulusK R ∧ zeroSet P = R) →
    ∀ ℒ : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜)),
      (∀ L ∈ ℒ, IsLineK L ∧ (L : Set (Fin 3 → 𝕜)) ⊆ zeroSet P) →
      (ℒ.filter fun L => 32 * P.totalDegree < richOn ℒ L).card ≤ 150 * P.totalDegree ^ 2

lemma fewRichLines_iff : FewRichLines ↔ FewRichLinesK ℝ := Iff.rfl

/-- Pairs `(ℓ, m) ∈ L × M` of distinct lines that meet. -/
noncomputable def meetPairs (L M : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜))) :
    Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜) × AffineSubspace 𝕜 (Fin 3 → 𝕜)) :=
  (L ×ˢ M).filter fun lm => lm.1 ≠ lm.2 ∧ ((lm.1 : Set (Fin 3 → 𝕜)) ∩ lm.2).Nonempty

/-- The number of meeting pairs of `L × M`. -/
noncomputable def meetCount (L M : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜))) : ℕ :=
  (meetPairs L M).card

/-- A family of pairwise disjoint subspaces. -/
def PwDisj (L : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜))) : Prop :=
  (L : Set (AffineSubspace 𝕜 (Fin 3 → 𝕜))).Pairwise fun a b =>
    Disjoint (a : Set (Fin 3 → 𝕜)) b

/-- No nonzero polynomial of degree `≤ 2` contains `s` lines of `L` and `t` lines of `M`. -/
def QuadSep (L M : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜))) (s t : ℝ) : Prop :=
  ∀ q : MvPolynomial (Fin 3) 𝕜, q ≠ 0 → q.totalDegree ≤ 2 →
    ((L.filter fun ℓ => (ℓ : Set (Fin 3 → 𝕜)) ⊆ zeroSet q).card : ℝ) < s ∨
    ((M.filter fun m => (m : Set (Fin 3 → 𝕜)) ⊆ zeroSet q).card : ℝ) < t

/-- Bipartite Guth–Katz bound (de Zeeuw, Lemma `guthkatz`, symmetric form). -/
def BipartiteBound (𝕜 : Type*) [Field 𝕜] : Prop :=
  ∀ (L M : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜))) (s t : ℝ), 0 ≤ s → 0 ≤ t →
    (∀ ℓ ∈ L, IsLineK ℓ) → (∀ m ∈ M, IsLineK m) → PwDisj L → PwDisj M → QuadSep L M s t →
    (meetCount L M : ℝ) ≤ 100000 * (Real.sqrt L.card * M.card + L.card * Real.sqrt M.card) +
      (t * L.card + s * M.card)

open Classical in
/-- Rudnev's point–plane bound over `𝕜` (`RudnevBound ℂ` is `HypRudnevC`, PRNRW.lean). -/
def RudnevBound (𝕜 : Type*) [Field 𝕜] : Prop :=
  ∃ C > (0 : ℝ), ∀ (P : Finset (Fin 3 → 𝕜)) (Q : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜))) (k : ℕ),
    (∀ q ∈ Q, Module.finrank 𝕜 q.direction = 2) → P.card ≤ Q.card →
    (∀ L : AffineSubspace 𝕜 (Fin 3 → 𝕜), Module.finrank 𝕜 L.direction = 1 →
      (P.filter (· ∈ L)).card ≤ k) →
    (((P ×ˢ Q).filter fun pq => pq.1 ∈ pq.2).card : ℝ) ≤
      C * ((P.card : ℝ) ^ (1/2 : ℝ) * Q.card + k * Q.card)

end Shared

section General

variable {𝕜 : Type*} [Field 𝕜]

set_option hygiene false in
local notation "𝕜³" => Fin 3 → 𝕜
set_option hygiene false in
local notation "LnK" => AffineSubspace 𝕜 (Fin 3 → 𝕜)

/-! ### Two lines -/

lemma inter_subsingleton {L L' : LnK} (hL : IsLineK L) (hL' : IsLineK L') (hne : L ≠ L') :
    ((L : Set 𝕜³) ∩ L').Subsingleton := by
  intro x hx y hy
  by_contra hxy
  exact hne (le_antisymm (isLineK_le_of_two_mem hL hxy hx.1 hy.1 hx.2 hy.2)
    (isLineK_le_of_two_mem hL' hxy hx.2 hy.2 hx.1 hy.1))

/-- The meeting point of two lines (`0` when they are disjoint). -/
noncomputable def meetPt (L L' : LnK) : 𝕜³ :=
  if h : ((L : Set 𝕜³) ∩ L').Nonempty then h.some else 0

lemma eq_meetPt {L L' : LnK} (hL : IsLineK L) (hL' : IsLineK L') (hne : L ≠ L') {p : 𝕜³}
    (hp : p ∈ L) (hp' : p ∈ L') : p = meetPt L L' := by
  have h : ((L : Set 𝕜³) ∩ L').Nonempty := ⟨p, hp, hp'⟩
  rw [meetPt, dif_pos h]
  exact inter_subsingleton hL hL' hne ⟨hp, hp'⟩ h.some_mem

lemma richSet_subsetK {ℒ : Finset LnK} {L : LnK} (hL : IsLineK L)
    (hℒ : ∀ L' ∈ ℒ, IsLineK L') :
    {p : 𝕜³ | p ∈ L ∧ ∃ L' ∈ ℒ, L' ≠ L ∧ p ∈ L'} ⊆ (((ℒ.erase L).image (meetPt L) : Finset 𝕜³) : Set 𝕜³) := by
  rintro p ⟨hp, L', hL', hne, hp'⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨L', Finset.mem_erase.mpr ⟨hne, hL'⟩,
    (eq_meetPt hL (hℒ L' hL') (Ne.symm hne) hp hp').symm⟩

lemma richOn_le_card {ℒ : Finset LnK} {L : LnK} (hL : IsLineK L)
    (hℒ : ∀ L' ∈ ℒ, IsLineK L') : richOn ℒ L ≤ ℒ.card := by
  calc richOn ℒ L ≤ (((ℒ.erase L).image (meetPt L) : Finset 𝕜³) : Set 𝕜³).ncard :=
        Set.ncard_le_ncard (richSet_subsetK hL hℒ) (Finset.finite_toSet _)
    _ = ((ℒ.erase L).image (meetPt L)).card := Set.ncard_coe_finset _
    _ ≤ (ℒ.erase L).card := Finset.card_image_le
    _ ≤ ℒ.card := Finset.card_erase_le

lemma card_le_richOn {ℒ : Finset LnK} {L : LnK} (hL : IsLineK L)
    (hℒ : ∀ L' ∈ ℒ, IsLineK L') (T : Finset 𝕜³)
    (hT : ∀ p ∈ T, p ∈ L ∧ ∃ L' ∈ ℒ, L' ≠ L ∧ p ∈ L') : T.card ≤ richOn ℒ L := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun p hp => hT p hp)
    ((Finset.finite_toSet _).subset (richSet_subsetK hL hℒ))

/-! ### Points on two lines of a family -/

/-- Points of `P` on at least two lines of `𝒜`. -/
noncomputable def pts (P : Finset 𝕜³) (𝒜 : Finset LnK) : Finset 𝕜³ :=
  P.filter fun p => 2 ≤ (𝒜.filter fun L => p ∈ L).card

/-- Points of `pts P 𝒜` on `L`. -/
noncomputable def ptsOn (P : Finset 𝕜³) (𝒜 : Finset LnK) (L : LnK) : Finset 𝕜³ :=
  (pts P 𝒜).filter fun p => p ∈ L

lemma mem_pts {P : Finset 𝕜³} {𝒜 : Finset LnK} {p : 𝕜³} :
    p ∈ pts P 𝒜 ↔ p ∈ P ∧ 2 ≤ (𝒜.filter fun L => p ∈ L).card := by
  rw [pts, Finset.mem_filter]

lemma mem_ptsOn {P : Finset 𝕜³} {𝒜 : Finset LnK} {L : LnK} {p : 𝕜³} :
    p ∈ ptsOn P 𝒜 L ↔ p ∈ pts P 𝒜 ∧ p ∈ L := by
  rw [ptsOn, Finset.mem_filter]

lemma pts_mono {P : Finset 𝕜³} {𝒜 ℬ : Finset LnK} (h : 𝒜 ⊆ ℬ) : pts P 𝒜 ⊆ pts P ℬ := by
  intro p hp
  rw [mem_pts] at hp ⊢
  exact ⟨hp.1, hp.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ h))⟩

lemma exists_other_of_mem_pts {P : Finset 𝕜³} {𝒜 : Finset LnK} {p : 𝕜³} (hp : p ∈ pts P 𝒜)
    (L : LnK) : ∃ L' ∈ 𝒜, L' ≠ L ∧ p ∈ L' := by
  have h2 := (mem_pts.mp hp).2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two h2)
  rw [Finset.mem_filter] at ha hb
  by_cases haL : a = L
  · exact ⟨b, hb.1, fun h => hab (haL.trans h.symm), hb.2⟩
  · exact ⟨a, ha.1, haL, ha.2⟩

lemma card_ptsOn_le_richOn {P : Finset 𝕜³} {𝒜 : Finset LnK} {L : LnK} (hL : IsLineK L)
    (h𝒜 : ∀ L' ∈ 𝒜, IsLineK L') : (ptsOn P 𝒜 L).card ≤ richOn 𝒜 L :=
  card_le_richOn hL h𝒜 _ fun p hp => by
    obtain ⟨hp1, hp2⟩ := mem_ptsOn.mp hp
    exact ⟨hp2, exists_other_of_mem_pts hp1 L⟩

lemma card_ptsOn_le {P : Finset 𝕜³} {𝒜 : Finset LnK} {L : LnK} (hL : IsLineK L)
    (h𝒜 : ∀ L' ∈ 𝒜, IsLineK L') : (ptsOn P 𝒜 L).card ≤ 𝒜.card :=
  (card_ptsOn_le_richOn hL h𝒜).trans (richOn_le_card hL h𝒜)

lemma pts_subset_union (P : Finset 𝕜³) (𝒜 ℬ : Finset LnK) :
    pts P 𝒜 ⊆ pts P ℬ ∪ (𝒜 \ ℬ).biUnion (ptsOn P 𝒜) := by
  intro p hp
  by_cases hB : p ∈ pts P ℬ
  · exact Finset.mem_union_left _ hB
  · apply Finset.mem_union_right
    have hp' := mem_pts.mp hp
    have hlt : ¬ 2 ≤ (ℬ.filter fun L => p ∈ L).card := fun h2 => hB (mem_pts.mpr ⟨hp'.1, h2⟩)
    have hns : ¬ (𝒜.filter fun L => p ∈ L) ⊆ ℬ.filter fun L => p ∈ L := fun hs =>
      hlt (hp'.2.trans (Finset.card_le_card hs))
    obtain ⟨L, hL, hLB⟩ := Finset.not_subset.mp hns
    rw [Finset.mem_filter] at hL
    exact Finset.mem_biUnion.mpr ⟨L, Finset.mem_sdiff.mpr ⟨hL.1, fun hb =>
      hLB (Finset.mem_filter.mpr ⟨hb, hL.2⟩)⟩, mem_ptsOn.mpr ⟨hp, hL.2⟩⟩

lemma card_pts_le (P : Finset 𝕜³) (𝒜 ℬ : Finset LnK) :
    (pts P 𝒜).card ≤ (pts P ℬ).card + ∑ L ∈ 𝒜 \ ℬ, (ptsOn P 𝒜 L).card :=
  (Finset.card_le_card (pts_subset_union P 𝒜 ℬ)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))

lemma pts_subset_biUnion (P : Finset 𝕜³) (𝒜 : Finset LnK) :
    pts P 𝒜 ⊆ 𝒜.biUnion (ptsOn P 𝒜) := by
  intro p hp
  obtain ⟨L, hL, -, hpL⟩ := exists_other_of_mem_pts hp ⊥
  exact Finset.mem_biUnion.mpr ⟨L, hL, mem_ptsOn.mpr ⟨hp, hpL⟩⟩

lemma card_pts_le_sq (P : Finset 𝕜³) {𝒜 : Finset LnK} (h𝒜 : ∀ L ∈ 𝒜, IsLineK L) :
    (pts P 𝒜).card ≤ 𝒜.card * 𝒜.card := by
  calc (pts P 𝒜).card ≤ (𝒜.biUnion (ptsOn P 𝒜)).card :=
        Finset.card_le_card (pts_subset_biUnion P 𝒜)
    _ ≤ ∑ L ∈ 𝒜, (ptsOn P 𝒜 L).card := Finset.card_biUnion_le
    _ ≤ ∑ _L ∈ 𝒜, 𝒜.card := Finset.sum_le_sum fun L hL => card_ptsOn_le (h𝒜 L hL) h𝒜
    _ = 𝒜.card * 𝒜.card := by rw [Finset.sum_const, smul_eq_mul]

lemma pts_subset_erase (P : Finset 𝕜³) (𝒜 : Finset LnK) (L : LnK) :
    pts P 𝒜 ⊆ pts P (𝒜.erase L) ∪ ptsOn P 𝒜 L := by
  intro p hp
  by_cases hpL : p ∈ L
  · exact Finset.mem_union_right _ (mem_ptsOn.mpr ⟨hp, hpL⟩)
  · apply Finset.mem_union_left
    rw [mem_pts] at hp ⊢
    refine ⟨hp.1, le_of_le_of_eq hp.2 ?_⟩
    congr 1
    ext L'
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun h => hpL (h ▸ h2), h1⟩, h2⟩
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h1, h2⟩

/-! ### Step 1: pruning to a stable family -/

lemma exists_stable (P : Finset 𝕜³) (ℒ : Finset LnK) {t : ℝ} (ht : 0 ≤ t) :
    ∃ 𝒜 ⊆ ℒ, ((pts P ℒ).card : ℝ) ≤ (pts P 𝒜).card + t * ℒ.card ∧
      ∀ L ∈ 𝒜, t ≤ ((ptsOn P 𝒜 L).card : ℝ) := by
  obtain ⟨𝒜, h𝒜, hmax⟩ := Finset.exists_max_image ℒ.powerset
    (fun 𝒜 : Finset LnK => ((pts P 𝒜).card : ℝ) - t * 𝒜.card) ⟨ℒ, Finset.mem_powerset_self ℒ⟩
  rw [Finset.mem_powerset] at h𝒜
  refine ⟨𝒜, h𝒜, ?_, ?_⟩
  · have h1 : ((pts P ℒ).card : ℝ) - t * ℒ.card ≤ (pts P 𝒜).card - t * 𝒜.card :=
      hmax ℒ (Finset.mem_powerset_self ℒ)
    have h2 : 0 ≤ t * (𝒜.card : ℝ) := mul_nonneg ht (Nat.cast_nonneg _)
    linarith
  · intro L hL
    have h1 : ((pts P (𝒜.erase L)).card : ℝ) - t * (𝒜.erase L).card ≤
        (pts P 𝒜).card - t * 𝒜.card :=
      hmax (𝒜.erase L) (Finset.mem_powerset.mpr ((Finset.erase_subset L 𝒜).trans h𝒜))
    have h2 : ((𝒜.erase L).card : ℝ) + 1 = 𝒜.card := by
      exact_mod_cast Finset.card_erase_add_one hL
    have h3 : ((pts P 𝒜).card : ℝ) ≤ (pts P (𝒜.erase L)).card + (ptsOn P 𝒜 L).card := by
      exact_mod_cast (Finset.card_le_card (pts_subset_erase P 𝒜 L)).trans
        (Finset.card_union_le _ _)
    have h4 : t * (𝒜.card : ℝ) = t * (𝒜.erase L).card + t := by rw [← h2]; ring
    linarith

/-! ### Step 2: degree reduction -/

/-- For `p` on `L` and on another line of `𝒜`: such a line (`L` otherwise). -/
noncomputable def witness (𝒜 : Finset LnK) (L : LnK) (p : 𝕜³) : LnK :=
  if h : ∃ L' ∈ 𝒜, L' ≠ L ∧ p ∈ L' then h.choose else L

lemma witness_spec {P : Finset 𝕜³} {𝒜 : Finset LnK} {L : LnK} {p : 𝕜³}
    (hp : p ∈ ptsOn P 𝒜 L) : witness 𝒜 L p ∈ 𝒜 ∧ witness 𝒜 L p ≠ L ∧ p ∈ witness 𝒜 L p := by
  have h : ∃ L' ∈ 𝒜, L' ≠ L ∧ p ∈ L' := exists_other_of_mem_pts (mem_ptsOn.mp hp).1 L
  rw [witness, dif_pos h]
  exact h.choose_spec

/-- Lines of `𝒜` through the points of `ptsOn P 𝒜 L`, one per point. -/
noncomputable def hitLines (P : Finset 𝕜³) (𝒜 : Finset LnK) (L : LnK) : Finset LnK :=
  (ptsOn P 𝒜 L).image (witness 𝒜 L)

lemma mem_hitLines {P : Finset 𝕜³} {𝒜 : Finset LnK} {L L' : LnK} :
    L' ∈ hitLines P 𝒜 L ↔ ∃ p ∈ ptsOn P 𝒜 L, witness 𝒜 L p = L' := by
  rw [hitLines, Finset.mem_image]

lemma hitLines_subset {P : Finset 𝕜³} {𝒜 : Finset LnK} {L : LnK} : hitLines P 𝒜 L ⊆ 𝒜 := by
  intro L' hL'
  obtain ⟨p, hp, rfl⟩ := mem_hitLines.mp hL'
  exact (witness_spec hp).1

lemma card_hitLines {P : Finset 𝕜³} {𝒜 : Finset LnK} {L : LnK} (hL : IsLineK L)
    (h𝒜 : ∀ L' ∈ 𝒜, IsLineK L') : (hitLines P 𝒜 L).card = (ptsOn P 𝒜 L).card := by
  rw [hitLines]
  apply Finset.card_image_of_injOn
  intro p hp q hq hpq
  rw [Finset.mem_coe] at hp hq
  have hp' := witness_spec hp
  have hq' := witness_spec hq
  have hqw : q ∈ witness 𝒜 L p := by rw [hpq]; exact hq'.2.2
  exact inter_subsingleton hL (h𝒜 _ hp'.1) (Ne.symm hp'.2.1)
    ⟨(mem_ptsOn.mp hp).2, hp'.2.2⟩ ⟨(mem_ptsOn.mp hq).2, hqw⟩

/-- L2 arithmetic: `|S| ≤ n² / 3750` lines fit in degree `⌊n / 25⌋`. -/
lemma count_ok {S : ℕ} {n : ℝ} (hn : 0 < n) (hS : 6 * (S : ℝ) ≤ n / 25 * (n / 25)) :
    S * (⌊n / 25⌋₊ + 1) < Nat.choose (⌊n / 25⌋₊ + 3) 3 := by
  have hD_lt : n / 25 < (⌊n / 25⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  set D := ⌊n / 25⌋₊
  have hch : (6 : ℝ) * (Nat.choose (D + 3) 3 : ℝ) = ((D : ℝ) + 1) * ((D : ℝ) + 2) * ((D : ℝ) + 3) := by
    exact_mod_cast choose_three_mul D
  have h0 : (0 : ℝ) ≤ n / 25 := div_nonneg hn.le (by norm_num)
  have hsq : n / 25 * (n / 25) < ((D : ℝ) + 1) * ((D : ℝ) + 1) := mul_self_lt_mul_self h0 hD_lt
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have key : 6 * (S : ℝ) < ((D : ℝ) + 2) * ((D : ℝ) + 3) := by nlinarith
  have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hmul := mul_lt_mul_of_pos_left key hD1
  have : (S : ℝ) * ((D : ℝ) + 1) < (Nat.choose (D + 3) 3 : ℝ) := by nlinarith
  exact_mod_cast this

variable [CharZero 𝕜]

lemma degree_reduction (P : Finset 𝕜³) {𝒜 : Finset LnK} (h𝒜 : ∀ L ∈ 𝒜, IsLineK L) {n : ℝ}
    (hn : 0 < n) (h𝒜n : (𝒜.card : ℝ) ≤ n * n)
    (hrich : ∀ L ∈ 𝒜, 75000 * n ≤ ((ptsOn P 𝒜 L).card : ℝ)) :
    ∃ Q : MvPolynomial (Fin 3) 𝕜, Q ≠ 0 ∧ (Q.totalDegree : ℝ) ≤ n / 25 ∧
      ∃ 𝒢 ⊆ 𝒜, (∀ L ∈ 𝒢, (L : Set 𝕜³) ⊆ zeroSet Q) ∧
        ((pts P 𝒜).card : ℝ) ≤ (pts P 𝒢).card + 𝒜.card * 𝒜.card / (2 * n) := by
  have hHU : ∀ L ∈ 𝒜, hitLines P 𝒜 L ⊆ 𝒜 := fun _ _ => hitLines_subset
  have hHrich : ∀ L ∈ 𝒜, 10 * n ≤ (1 / 7500 : ℝ) * (hitLines P 𝒜 L).card := by
    intro L hL
    rw [card_hitLines (h𝒜 L hL) h𝒜]
    linarith [hrich L hL]
  obtain ⟨S, hSU, hScard, hbad⟩ := exists_sample (hitLines P 𝒜) (U := 𝒜) (ρ := 1 / 7500)
    (N := n) ⟨by norm_num, by norm_num⟩ hn hHU hHrich
  obtain ⟨bad, hbad_def⟩ : ∃ bad : Finset LnK,
      bad = 𝒜.filter fun i => ((hitLines P 𝒜 i ∩ S).card : ℝ) < n := ⟨_, rfl⟩
  rw [← hbad_def] at hbad
  have hD_le : ((⌊n / 25⌋₊ : ℕ) : ℝ) ≤ n / 25 := Nat.floor_le (div_nonneg hn.le (by norm_num))
  have hSl : ∀ L ∈ S, IsLineK L := fun L hL => h𝒜 L (hSU hL)
  have hS6 : 6 * (S.card : ℝ) ≤ n / 25 * (n / 25) := by nlinarith
  obtain ⟨Q, hQ0, hQdeg, hQS⟩ :=
    exists_poly_vanishing_affineLinesK ⌊n / 25⌋₊ S hSl (count_ok hn hS6)
  have hQd : (Q.totalDegree : ℝ) ≤ n / 25 := le_trans (by exact_mod_cast hQdeg) hD_le
  refine ⟨Q, hQ0, hQd, 𝒜 \ bad, Finset.sdiff_subset, ?_, ?_⟩
  · intro L hL
    obtain ⟨hLA, hLb⟩ := Finset.mem_sdiff.mp hL
    have hnb : ¬ ((hitLines P 𝒜 L ∩ S).card : ℝ) < n := fun h =>
      hLb (by rw [hbad_def]; exact Finset.mem_filter.mpr ⟨hLA, h⟩)
    by_contra hsub
    have hT : ∀ x ∈ (ptsOn P 𝒜 L).filter (fun p => witness 𝒜 L p ∈ S),
        x ∈ L ∧ MvPolynomial.eval x Q = 0 := by
      intro x hx
      obtain ⟨hxX, hxS⟩ := Finset.mem_filter.mp hx
      exact ⟨(mem_ptsOn.mp hxX).2, mem_zeroSet.mp (hQS _ hxS (witness_spec hxX).2.2)⟩
    have hTle := card_inter_le_of_not_subsetK (h𝒜 L hLA) hsub _ hT
    have hHT : (hitLines P 𝒜 L ∩ S).card ≤
        ((ptsOn P 𝒜 L).filter (fun p => witness 𝒜 L p ∈ S)).card := by
      calc (hitLines P 𝒜 L ∩ S).card
          ≤ (((ptsOn P 𝒜 L).filter (fun p => witness 𝒜 L p ∈ S)).image (witness 𝒜 L)).card := by
            apply Finset.card_le_card
            intro L' hL'
            obtain ⟨hL'1, hL'2⟩ := Finset.mem_inter.mp hL'
            obtain ⟨p, hp, rfl⟩ := mem_hitLines.mp hL'1
            exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hL'2⟩, rfl⟩
        _ ≤ _ := Finset.card_image_le
    have h1 : (((ptsOn P 𝒜 L).filter (fun p => witness 𝒜 L p ∈ S)).card : ℝ) ≤ n / 25 :=
      le_trans (by exact_mod_cast hTle.trans hQdeg) hD_le
    have h2 : n ≤ (((ptsOn P 𝒜 L).filter (fun p => witness 𝒜 L p ∈ S)).card : ℝ) :=
      le_trans (not_lt.mp hnb) (by exact_mod_cast hHT)
    linarith
  · have h1 := card_pts_le P 𝒜 (𝒜 \ bad)
    have hsd : 𝒜 \ (𝒜 \ bad) ⊆ bad := by
      intro L hL
      rw [Finset.mem_sdiff, Finset.mem_sdiff] at hL
      by_contra hb
      exact hL.2 ⟨hL.1, hb⟩
    have h2 : ∑ L ∈ 𝒜 \ (𝒜 \ bad), (ptsOn P 𝒜 L).card ≤ bad.card * 𝒜.card := by
      calc ∑ L ∈ 𝒜 \ (𝒜 \ bad), (ptsOn P 𝒜 L).card ≤ ∑ _L ∈ 𝒜 \ (𝒜 \ bad), 𝒜.card :=
            Finset.sum_le_sum fun L hL => card_ptsOn_le (h𝒜 L (Finset.mem_sdiff.mp hL).1) h𝒜
        _ = (𝒜 \ (𝒜 \ bad)).card * 𝒜.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ bad.card * 𝒜.card := Nat.mul_le_mul_right _ (Finset.card_le_card hsd)
    have h3 : ((pts P 𝒜).card : ℝ) ≤ (pts P (𝒜 \ bad)).card + bad.card * 𝒜.card := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    have h4 : (bad.card : ℝ) * 𝒜.card ≤ 𝒜.card / (2 * n) * 𝒜.card :=
      mul_le_mul_of_nonneg_right hbad (Nat.cast_nonneg _)
    have h5 : (𝒜.card : ℝ) / (2 * n) * 𝒜.card = 𝒜.card * 𝒜.card / (2 * n) := by ring
    linarith

/-! ### Step 3: factors of `Q` and the least-index partition -/

lemma totalDegree_multiset_prod_eq (s : Multiset (MvPolynomial (Fin 3) 𝕜))
    (hs : ∀ f ∈ s, f ≠ 0) : s.prod.totalDegree = (s.map MvPolynomial.totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      MvPolynomial.totalDegree_mul_of_isDomain (hs a (Multiset.mem_cons.mpr (Or.inl rfl)))
        (Multiset.prod_ne_zero fun h => hs 0 (Multiset.mem_cons_of_mem h) rfl),
      ih fun f hf => hs f (Multiset.mem_cons_of_mem hf)]

lemma sum_range_getD {β : Type*} (l : List β) (f : β → ℕ) (b : β) :
    ∑ i ∈ Finset.range l.length, f (l.getD i b) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    omega

lemma getD_eq_of_lt {β : Type*} (l : List β) (b : β) {i : ℕ} (hi : i < l.length) :
    l.getD i b = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- A line in `Z Q` lies in the zero set of an irreducible factor of `Q`. -/
lemma exists_factor_line {Q : MvPolynomial (Fin 3) 𝕜} (hQ : Q ≠ 0) {L : LnK} (hL : IsLineK L)
    (hLQ : (L : Set 𝕜³) ⊆ zeroSet Q) :
    ∃ f ∈ UniqueFactorizationMonoid.factors Q, (L : Set 𝕜³) ⊆ zeroSet f := by
  obtain ⟨a, v, -, hLe⟩ := IsLineK.exists_eq_line hL
  rw [hLe] at hLQ ⊢
  by_contra hcon
  push_neg at hcon
  have hne : ∀ f ∈ UniqueFactorizationMonoid.factors Q, restrictLine f a v ≠ 0 := by
    intro f hf h0
    apply hcon f hf
    rintro x ⟨t, rfl⟩
    rw [mem_zeroSet, ← eval_restrictLine, h0, Polynomial.eval_zero]
  have hQ0 : restrictLine Q a v = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_restrictLine, Polynomial.eval_zero]
    exact hLQ ⟨t, rfl⟩
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQ
  have hprod : ((UniqueFactorizationMonoid.factors Q).map
      fun f => restrictLine f a v).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨f, hf, hf0⟩ := Multiset.mem_map.mp h
    exact hne f hf hf0
  have hu0 : restrictLine (u : MvPolynomial (Fin 3) 𝕜) a v ≠ 0 :=
    (u.isUnit.map (MvPolynomial.aeval fun i =>
      Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)).ne_zero
  have hsplit : restrictLine ((UniqueFactorizationMonoid.factors Q).prod *
      (u : MvPolynomial (Fin 3) 𝕜)) a v =
      ((UniqueFactorizationMonoid.factors Q).map fun f => restrictLine f a v).prod *
        restrictLine (u : MvPolynomial (Fin 3) 𝕜) a v := by
    show MvPolynomial.aeval _ _ = _
    rw [map_mul, map_multiset_prod]
    rfl
  rw [← hu, hsplit] at hQ0
  exact mul_ne_zero hprod hu0 hQ0

/-- The irreducible factors of `Q ≠ 0` as an indexed family `fac 0, …, fac (k-1)`. -/
lemma exists_factor_list {Q : MvPolynomial (Fin 3) 𝕜} (hQ : Q ≠ 0) :
    ∃ (fac : ℕ → MvPolynomial (Fin 3) 𝕜) (k : ℕ), (∀ i < k, Irreducible (fac i)) ∧
      ∑ i ∈ Finset.range k, (fac i).totalDegree ≤ Q.totalDegree ∧
      ∀ L : LnK, IsLineK L → (L : Set 𝕜³) ⊆ zeroSet Q →
        ∃ i < k, (L : Set 𝕜³) ⊆ zeroSet (fac i) := by
  obtain ⟨l, hl⟩ : ∃ l : List (MvPolynomial (Fin 3) 𝕜),
      l = (UniqueFactorizationMonoid.factors Q).toList := ⟨_, rfl⟩
  have hmem : ∀ f, f ∈ l ↔ f ∈ UniqueFactorizationMonoid.factors Q := fun f => by
    rw [hl, Multiset.mem_toList]
  refine ⟨fun i => l.getD i 0, l.length, ?_, ?_, ?_⟩
  · intro i hi
    have hmemi : l.getD i 0 ∈ UniqueFactorizationMonoid.factors Q := by
      rw [← hmem, getD_eq_of_lt l 0 hi]
      exact List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩
    exact UniqueFactorizationMonoid.irreducible_of_factor _ hmemi
  · show ∑ i ∈ Finset.range l.length, (l.getD i 0).totalDegree ≤ Q.totalDegree
    rw [sum_range_getD l MvPolynomial.totalDegree 0]
    calc (l.map MvPolynomial.totalDegree).sum
        = ((UniqueFactorizationMonoid.factors Q).map MvPolynomial.totalDegree).sum := by
          rw [hl, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
      _ = (UniqueFactorizationMonoid.factors Q).prod.totalDegree :=
          (totalDegree_multiset_prod_eq _ fun f hf =>
            (UniqueFactorizationMonoid.irreducible_of_factor f hf).ne_zero).symm
      _ ≤ Q.totalDegree := MvPolynomial.totalDegree_le_of_dvd_of_isDomain
          (UniqueFactorizationMonoid.factors_prod hQ).dvd hQ
  · intro L hL hLQ
    obtain ⟨f, hf, hLf⟩ := exists_factor_line hQ hL hLQ
    obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.mp ((hmem f).mpr hf)
    refine ⟨i, hi, ?_⟩
    show (L : Set 𝕜³) ⊆ zeroSet (l.getD i 0)
    rw [getD_eq_of_lt l 0 hi, hfi]
    exact hLf

lemma exists_least_index {ι : Type*} (s : Finset ι) (q : ι → ℕ → Prop)
    (h : ∀ x ∈ s, ∃ i, q x i) : ∃ j : ι → ℕ, ∀ x ∈ s, q x (j x) ∧ ∀ i < j x, ¬ q x i :=
  ⟨fun x => sInf {i | q x i}, fun x hx =>
    ⟨Nat.sInf_mem (h x hx), fun _ hi => Nat.notMem_of_lt_sInf hi⟩⟩

/-! ### Planes: polynomials of degree one -/

lemma eval_affine {f : MvPolynomial (Fin 3) 𝕜} (hf : f.totalDegree ≤ 1) (a v : 𝕜³) (t : 𝕜) :
    MvPolynomial.eval (a + t • v) f =
      MvPolynomial.eval a f + t * (MvPolynomial.eval (a + v) f - MvPolynomial.eval a f) := by
  have hd : (restrictLine f a v).natDegree ≤ 1 := (natDegree_restrictLine_le f a v).trans hf
  have h := Polynomial.eq_X_add_C_of_natDegree_le_one hd
  have e0 : MvPolynomial.eval a f = (restrictLine f a v).eval 0 := by
    rw [eval_restrictLine, zero_smul, add_zero]
  have e1 : MvPolynomial.eval (a + v) f = (restrictLine f a v).eval 1 := by
    rw [eval_restrictLine, one_smul]
  rw [← eval_restrictLine, e0, e1, h]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- The linear part `x ↦ f x - f 0` of a polynomial of degree at most one. -/
noncomputable def linPart (f : MvPolynomial (Fin 3) 𝕜) (hf : f.totalDegree ≤ 1) : 𝕜³ →ₗ[𝕜] 𝕜 where
  toFun x := MvPolynomial.eval x f - MvPolynomial.eval 0 f
  map_add' x y := by
    have h1 := eval_affine hf 0 (x + y) (1 / 2)
    have h2 := eval_affine hf x (y - x) (1 / 2)
    have e : (0 : 𝕜³) + (1 / 2 : 𝕜) • (x + y) = x + (1 / 2 : 𝕜) • (y - x) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
      ring
    have e2 : x + (y - x) = y := by abel
    rw [e, zero_add] at h1
    rw [e2] at h2
    show MvPolynomial.eval (x + y) f - MvPolynomial.eval 0 f =
      (MvPolynomial.eval x f - MvPolynomial.eval 0 f) + (MvPolynomial.eval y f - MvPolynomial.eval 0 f)
    linear_combination 2 * h2 - 2 * h1
  map_smul' c x := by
    have h := eval_affine hf 0 x c
    rw [zero_add, zero_add] at h
    show MvPolynomial.eval (c • x) f - MvPolynomial.eval 0 f =
      c • (MvPolynomial.eval x f - MvPolynomial.eval 0 f)
    rw [smul_eq_mul]
    linear_combination h

lemma linPart_apply {f : MvPolynomial (Fin 3) 𝕜} (hf : f.totalDegree ≤ 1) (x : 𝕜³) :
    linPart f hf x = MvPolynomial.eval x f - MvPolynomial.eval 0 f := rfl

/-- The zero set of a polynomial of total degree one lies in a plane. -/
lemma exists_plane_of_totalDegree_eq_one {f : MvPolynomial (Fin 3) 𝕜} (hf : f.totalDegree = 1) :
    ∃ Pl : LnK, IsPlaneK Pl ∧ zeroSet f ⊆ (Pl : Set 𝕜³) := by
  have hℓ0 : linPart f hf.le ≠ 0 := by
    intro h0
    have hc : f = MvPolynomial.C (MvPolynomial.eval 0 f) := by
      apply MvPolynomial.funext
      intro x
      have := LinearMap.congr_fun h0 x
      rw [linPart_apply, LinearMap.zero_apply] at this
      rw [MvPolynomial.eval_C]
      linear_combination this
    have hdeg := congrArg MvPolynomial.totalDegree hc
    rw [MvPolynomial.totalDegree_C] at hdeg
    omega
  obtain ⟨w, hw⟩ : ∃ w, linPart f hf.le w ≠ 0 := by
    by_contra h
    push_neg at h
    exact hℓ0 (LinearMap.ext h)
  have hsurj : Function.Surjective (linPart f hf.le) := fun r =>
    ⟨(r / linPart f hf.le w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩
  have hrange : Module.finrank 𝕜 (LinearMap.range (linPart f hf.le)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hker : Module.finrank 𝕜 (LinearMap.ker (linPart f hf.le)) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker (linPart f hf.le)
    rw [hrange, Module.finrank_fin_fun] at this
    omega
  let x₀ : 𝕜³ := if h : (zeroSet f).Nonempty then h.some else 0
  refine ⟨AffineSubspace.mk' x₀ (LinearMap.ker (linPart f hf.le)), ?_, ?_⟩
  · show Module.finrank 𝕜 (AffineSubspace.mk' x₀ (LinearMap.ker (linPart f hf.le))).direction = 2
    rw [AffineSubspace.direction_mk']
    exact hker
  · intro x hx
    have hne : (zeroSet f).Nonempty := ⟨x, hx⟩
    have hx₀ : x₀ ∈ zeroSet f := by
      simp only [x₀, dif_pos hne]
      exact hne.some_mem
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub,
      linPart_apply, linPart_apply]
    rw [mem_zeroSet] at hx hx₀
    rw [hx, hx₀]
    ring

/-! ### Step 3: one class of the partition -/

lemma class_bound (hL10 : FewRichLinesK 𝕜) (P : Finset 𝕜³) {𝒞 : Finset LnK}
    {f : MvPolynomial (Fin 3) 𝕜} (hf : Irreducible f) {d : ℕ} (hfd : f.totalDegree ≤ d)
    (h𝒞 : ∀ L ∈ 𝒞, IsLineK L ∧ (L : Set 𝕜³) ⊆ zeroSet f) {s : ℝ} (hs : 0 ≤ s)
    (hpl : ∀ Pl : LnK, IsPlaneK Pl → (∀ L ∈ 𝒞, (L : Set 𝕜³) ⊆ (Pl : Set 𝕜³)) →
      (𝒞.card : ℝ) ≤ s)
    (hreg : ∀ R : Set 𝕜³, IsRegulusK R → (∀ L ∈ 𝒞, (L : Set 𝕜³) ⊆ R) → (𝒞.card : ℝ) ≤ s) :
    ∃ E' ⊆ 𝒞, ∃ R' : Finset 𝕜³, E'.card ≤ 150 * f.totalDegree ^ 2 ∧
      pts P 𝒞 ⊆ pts P E' ∪ R' ∧ (R'.card : ℝ) ≤ (32 * d + s) * 𝒞.card := by
  have hlines : ∀ L ∈ 𝒞, IsLineK L := fun L hL => (h𝒞 L hL).1
  by_cases hgood : f.totalDegree ≠ 1 ∧ ¬ ∃ R : Set 𝕜³, IsRegulusK R ∧ zeroSet f = R
  · obtain ⟨E', hE'⟩ : ∃ E' : Finset LnK,
        E' = 𝒞.filter fun L => 32 * f.totalDegree < richOn 𝒞 L := ⟨_, rfl⟩
    have hE'sub : E' ⊆ 𝒞 := by rw [hE']; exact Finset.filter_subset _ _
    have hE'card : E'.card ≤ 150 * f.totalDegree ^ 2 := by
      rw [hE']; exact hL10 f hf hgood.1 hgood.2 𝒞 h𝒞
    refine ⟨E', hE'sub, (𝒞 \ E').biUnion (ptsOn P 𝒞), hE'card, pts_subset_union P 𝒞 E', ?_⟩
    have h2 : ∑ L ∈ 𝒞 \ E', (ptsOn P 𝒞 L).card ≤ 𝒞.card * (32 * d) := by
      calc ∑ L ∈ 𝒞 \ E', (ptsOn P 𝒞 L).card ≤ ∑ _L ∈ 𝒞 \ E', 32 * d := by
            apply Finset.sum_le_sum
            intro L hL
            obtain ⟨hL𝒞, hLE⟩ := Finset.mem_sdiff.mp hL
            have hnr : ¬ 32 * f.totalDegree < richOn 𝒞 L := fun h =>
              hLE (by rw [hE']; exact Finset.mem_filter.mpr ⟨hL𝒞, h⟩)
            calc (ptsOn P 𝒞 L).card ≤ richOn 𝒞 L := card_ptsOn_le_richOn (hlines L hL𝒞) hlines
              _ ≤ 32 * f.totalDegree := not_lt.mp hnr
              _ ≤ 32 * d := Nat.mul_le_mul_left _ hfd
        _ ≤ ∑ _L ∈ 𝒞, 32 * d := Finset.sum_le_sum_of_subset Finset.sdiff_subset
        _ = 𝒞.card * (32 * d) := by rw [Finset.sum_const, smul_eq_mul]
    have h3 : (((𝒞 \ E').biUnion (ptsOn P 𝒞)).card : ℝ) ≤ (𝒞.card : ℝ) * (32 * d) := by
      exact_mod_cast Finset.card_biUnion_le.trans h2
    have h4 : 0 ≤ s * (𝒞.card : ℝ) := mul_nonneg hs (Nat.cast_nonneg _)
    linarith
  · have hle : (𝒞.card : ℝ) ≤ s := by
      rcases not_and_or.mp hgood with h1 | h2
      · obtain ⟨Pl, hPl, hsub⟩ := exists_plane_of_totalDegree_eq_one (not_not.mp h1)
        exact hpl Pl hPl fun L hL => (h𝒞 L hL).2.trans hsub
      · obtain ⟨R, hR, hRe⟩ := not_not.mp h2
        exact hreg R hR fun L hL => by rw [← hRe]; exact (h𝒞 L hL).2
    refine ⟨∅, Finset.empty_subset _, pts P 𝒞, by simp, Finset.subset_union_right, ?_⟩
    have h1 : ((pts P 𝒞).card : ℝ) ≤ 𝒞.card * 𝒞.card := by
      exact_mod_cast card_pts_le_sq P hlines
    have h2 : (𝒞.card : ℝ) * 𝒞.card ≤ s * 𝒞.card :=
      mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
    have h3 : (0 : ℝ) ≤ 32 * d * 𝒞.card := by positivity
    linarith

/-! ### Step 3: all classes -/

lemma component_bound (hL10 : FewRichLinesK 𝕜) (P : Finset 𝕜³) {𝒢 : Finset LnK}
    (h𝒢 : ∀ L ∈ 𝒢, IsLineK L) {s : ℝ} (hs : 0 ≤ s)
    (hpl : ∀ Pl : LnK, IsPlaneK Pl →
      ((𝒢.filter fun L : LnK => (L : Set 𝕜³) ⊆ (Pl : Set 𝕜³)).card : ℝ) ≤ s)
    (hreg : ∀ R : Set 𝕜³, IsRegulusK R →
      ((𝒢.filter fun L : LnK => (L : Set 𝕜³) ⊆ R).card : ℝ) ≤ s)
    {Q : MvPolynomial (Fin 3) 𝕜} (hQ : Q ≠ 0) (hQ𝒢 : ∀ L ∈ 𝒢, (L : Set 𝕜³) ⊆ zeroSet Q) :
    ∃ E ⊆ 𝒢, (E.card : ℝ) ≤ 150 * (Q.totalDegree : ℝ) ^ 2 ∧
      ((pts P 𝒢).card : ℝ) ≤ (pts P E).card + (33 * Q.totalDegree + s) * 𝒢.card := by
  obtain ⟨fac, k, hirr, hsum, hcov⟩ := exists_factor_list hQ
  obtain ⟨j, hj⟩ := exists_least_index 𝒢 (fun L i => i < k ∧ (L : Set 𝕜³) ⊆ zeroSet (fac i))
    fun L hL => hcov L (h𝒢 L hL) (hQ𝒢 L hL)
  have hjk : ∀ L ∈ 𝒢, j L < k := fun L hL => (hj L hL).1.1
  have hjZ : ∀ L ∈ 𝒢, (L : Set 𝕜³) ⊆ zeroSet (fac (j L)) := fun L hL => (hj L hL).1.2
  have hjmin : ∀ L ∈ 𝒢, ∀ i < j L, ¬ (L : Set 𝕜³) ⊆ zeroSet (fac i) :=
    fun L hL i hi hsub => (hj L hL).2 i hi ⟨hi.trans (hjk L hL), hsub⟩
  have hdeg : ∀ i < k, (fac i).totalDegree ≤ Q.totalDegree := fun i hi =>
    le_trans (Finset.single_le_sum (f := fun i => (fac i).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hi)) hsum
  have hcl : ∀ i ∈ Finset.range k, ∃ E' ⊆ 𝒢.filter (fun L => j L = i), ∃ R' : Finset 𝕜³,
      E'.card ≤ 150 * (fac i).totalDegree ^ 2 ∧
      pts P (𝒢.filter fun L => j L = i) ⊆ pts P E' ∪ R' ∧
      (R'.card : ℝ) ≤ (32 * Q.totalDegree + s) * (𝒢.filter fun L => j L = i).card := by
    intro i hi
    have hik := Finset.mem_range.mp hi
    refine class_bound hL10 P (hirr i hik) (hdeg i hik) ?_ hs ?_ ?_
    · intro L hL
      obtain ⟨hL𝒢, hji⟩ := Finset.mem_filter.mp hL
      refine ⟨h𝒢 L hL𝒢, ?_⟩
      rw [← hji]
      exact hjZ L hL𝒢
    · intro Pl hPl hsub
      have hss : 𝒢.filter (fun L => j L = i) ⊆
          𝒢.filter fun L : LnK => (L : Set 𝕜³) ⊆ (Pl : Set 𝕜³) := fun L hL =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1, hsub L hL⟩
      exact le_trans (by exact_mod_cast Finset.card_le_card hss) (hpl Pl hPl)
    · intro R hR hsub
      have hss : 𝒢.filter (fun L => j L = i) ⊆
          𝒢.filter fun L : LnK => (L : Set 𝕜³) ⊆ R := fun L hL =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1, hsub L hL⟩
      exact le_trans (by exact_mod_cast Finset.card_le_card hss) (hreg R hR)
  choose! E' hE'sub R' hR' using hcl
  refine ⟨(Finset.range k).biUnion E', ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨i, hi, hLi⟩ := Finset.mem_biUnion.mp hL
    exact (Finset.mem_filter.mp (hE'sub i hi hLi)).1
  · have h1 : ((Finset.range k).biUnion E').card ≤
        ∑ i ∈ Finset.range k, 150 * (fac i).totalDegree ^ 2 :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi => (hR' i hi).1)
    have h2 : ∑ i ∈ Finset.range k, (fac i).totalDegree ^ 2 ≤ Q.totalDegree ^ 2 := by
      calc ∑ i ∈ Finset.range k, (fac i).totalDegree ^ 2
          ≤ ∑ i ∈ Finset.range k, (fac i).totalDegree * Q.totalDegree :=
            Finset.sum_le_sum fun i hi => by
              rw [sq]; exact Nat.mul_le_mul_left _ (hdeg i (Finset.mem_range.mp hi))
        _ = (∑ i ∈ Finset.range k, (fac i).totalDegree) * Q.totalDegree :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ Q.totalDegree * Q.totalDegree := Nat.mul_le_mul_right _ hsum
        _ = Q.totalDegree ^ 2 := (sq _).symm
    rw [← Finset.mul_sum] at h1
    exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
  · obtain ⟨B, hB⟩ : ∃ B : Finset 𝕜³, B = 𝒢.biUnion fun L =>
        P.filter fun p => p ∈ L ∧ ∃ i < j L, MvPolynomial.eval p (fac i) = 0 := ⟨_, rfl⟩
    have hcover : pts P 𝒢 ⊆ (B ∪ pts P ((Finset.range k).biUnion E')) ∪
        (Finset.range k).biUnion R' := by
      intro p hp
      obtain ⟨hpP, hp2⟩ := mem_pts.mp hp
      obtain ⟨L₁, h₁, L₂, h₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hp2)
      rw [Finset.mem_filter] at h₁ h₂
      have hBmem : ∀ {L L' : LnK}, L ∈ 𝒢 → L' ∈ 𝒢 → p ∈ L → p ∈ L' → j L < j L' → p ∈ B := by
        intro L L' hL hL' hpL hpL' hlt
        rw [hB, Finset.mem_biUnion]
        exact ⟨L', hL', Finset.mem_filter.mpr
          ⟨hpP, hpL', j L, hlt, mem_zeroSet.mp (hjZ L hL hpL)⟩⟩
      rcases lt_trichotomy (j L₁) (j L₂) with hlt | heq | hgt
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hBmem h₁.1 h₂.1 h₁.2 h₂.2 hlt))
      · have hi : j L₁ ∈ Finset.range k := Finset.mem_range.mpr (hjk L₁ h₁.1)
        have hpc : p ∈ pts P (𝒢.filter fun L => j L = j L₁) := by
          rw [mem_pts]
          refine ⟨hpP, ?_⟩
          have : 1 < ((𝒢.filter fun L => j L = j L₁).filter fun L => p ∈ L).card :=
            Finset.one_lt_card.mpr ⟨L₁, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨h₁.1, rfl⟩, h₁.2⟩, L₂, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨h₂.1, heq.symm⟩, h₂.2⟩, hne⟩
          omega
        rcases Finset.mem_union.mp ((hR' _ hi).2.1 hpc) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (pts_mono (Finset.subset_biUnion_of_mem E' hi) h))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hi, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hBmem h₂.1 h₁.1 h₂.2 h₁.2 hgt))
    have hBcard : B.card ≤ 𝒢.card * Q.totalDegree := by
      have hper : ∀ L ∈ 𝒢, (P.filter fun p => p ∈ L ∧
          ∃ i < j L, MvPolynomial.eval p (fac i) = 0).card ≤ Q.totalDegree := by
        intro L hL
        calc (P.filter fun p => p ∈ L ∧ ∃ i < j L, MvPolynomial.eval p (fac i) = 0).card
            ≤ ((Finset.range (j L)).biUnion fun i =>
                P.filter fun p => p ∈ L ∧ MvPolynomial.eval p (fac i) = 0).card := by
              apply Finset.card_le_card
              intro p hp
              obtain ⟨hpP, hpL, i, hi, hev⟩ := Finset.mem_filter.mp hp
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
                Finset.mem_filter.mpr ⟨hpP, hpL, hev⟩⟩
          _ ≤ ∑ i ∈ Finset.range (j L),
                (P.filter fun p => p ∈ L ∧ MvPolynomial.eval p (fac i) = 0).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ i ∈ Finset.range (j L), (fac i).totalDegree := by
              apply Finset.sum_le_sum
              intro i hi
              exact card_inter_le_of_not_subsetK (h𝒢 L hL)
                (hjmin L hL i (Finset.mem_range.mp hi)) _ fun x hx => (Finset.mem_filter.mp hx).2
          _ ≤ ∑ i ∈ Finset.range k, (fac i).totalDegree :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (hjk L hL).le)
          _ ≤ Q.totalDegree := hsum
      have := Finset.sum_le_card_nsmul _ _ _ hper
      rw [smul_eq_mul] at this
      rw [hB]
      exact Finset.card_biUnion_le.trans this
    have hRcard : (((Finset.range k).biUnion R').card : ℝ) ≤
        (32 * Q.totalDegree + s) * 𝒢.card := by
      have h1 : (((Finset.range k).biUnion R').card : ℝ) ≤
          ∑ i ∈ Finset.range k, ((R' i).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∑ i ∈ Finset.range k, ((R' i).card : ℝ) ≤ ∑ i ∈ Finset.range k,
          (32 * Q.totalDegree + s) * ((𝒢.filter fun L => j L = i).card : ℝ) :=
        Finset.sum_le_sum fun i hi => (hR' i hi).2.2
      have h3 : ∑ i ∈ Finset.range k, ((𝒢.filter fun L => j L = i).card : ℝ) = 𝒢.card := by
        have := Finset.card_eq_sum_card_fiberwise (f := j) (s := 𝒢) (t := Finset.range k)
          fun L hL => Finset.mem_range.mpr (hjk L hL)
        exact_mod_cast this.symm
      rw [← Finset.mul_sum, h3] at h2
      linarith
    have h1 : (pts P 𝒢).card ≤ B.card + (pts P ((Finset.range k).biUnion E')).card +
        ((Finset.range k).biUnion R').card :=
      (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h1' : ((pts P 𝒢).card : ℝ) ≤ B.card + (pts P ((Finset.range k).biUnion E')).card +
        ((Finset.range k).biUnion R').card := by exact_mod_cast h1
    have hB' : (B.card : ℝ) ≤ 𝒢.card * Q.totalDegree := by exact_mod_cast hBcard
    linarith

/-! ### The induction -/

lemma exists_isRegulus : ∃ R : Set 𝕜³, IsRegulusK R := ⟨_, 1, rfl⟩

lemma card_filter_le_of_subset {ℬ ℒ : Finset LnK} (h : ℬ ⊆ ℒ) (q : LnK → Prop) :
    ((ℬ.filter q).card : ℝ) ≤ (ℒ.filter q).card := by
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter q h)

/-- **Main induction** (strong induction on `m = |ℒ|`). -/
theorem cps_bound_aux (hL10 : FewRichLinesK 𝕜) (m : ℕ) :
    ∀ ℒ : Finset LnK, ℒ.card = m → ∀ s : ℝ, 0 ≤ s → (∀ L ∈ ℒ, IsLineK L) →
      (∀ Pl : LnK, IsPlaneK Pl →
        ((ℒ.filter fun L : LnK => (L : Set 𝕜³) ⊆ (Pl : Set 𝕜³)).card : ℝ) ≤ s) →
      (∀ R : Set 𝕜³, IsRegulusK R → ((ℒ.filter fun L : LnK => (L : Set 𝕜³) ⊆ R).card : ℝ) ≤ s) →
      ∀ P : Finset 𝕜³, (∀ p ∈ P, 2 ≤ (ℒ.filter fun L => p ∈ L).card) →
        (P.card : ℝ) ≤ 100000 * ((ℒ.card : ℝ) * Real.sqrt ℒ.card + s * ℒ.card) := by
  refine Nat.strong_induction_on m ?_
  intro m ih ℒ hm s hs hℒ hpl hreg P hP
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    have hℒ0 : ℒ = ∅ := Finset.card_eq_zero.mp hm
    rcases P.eq_empty_or_nonempty with hP0 | ⟨p, hp⟩
    · rw [hP0, hm]
      simp
    · have := hP p hp
      rw [hℒ0, Finset.filter_empty, Finset.card_empty] at this
      omega
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hpos
    have hcard : (ℒ.card : ℝ) = m := by exact_mod_cast hm
    rw [hcard]
    obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = Real.sqrt m := ⟨_, rfl⟩
    rw [← hn_def]
    have hn : 0 < n := by rw [hn_def]; exact Real.sqrt_pos.mpr hmR
    have hnn : n * n = m := by rw [hn_def]; exact Real.mul_self_sqrt hmR.le
    have hPpts : pts P ℒ = P := Finset.filter_true_of_mem hP
    -- Step 1: pruning
    obtain ⟨𝒜, h𝒜ℒ, hprune, hstable⟩ := exists_stable P ℒ (t := 75000 * n) (by linarith)
    rw [hPpts, hcard] at hprune
    have h𝒜l : ∀ L ∈ 𝒜, IsLineK L := fun L hL => hℒ L (h𝒜ℒ hL)
    have h𝒜m : (𝒜.card : ℝ) ≤ m := by rw [← hcard]; exact_mod_cast Finset.card_le_card h𝒜ℒ
    -- Step 2: degree reduction
    obtain ⟨Q, hQ0, hQd, 𝒢, h𝒢𝒜, hQ𝒢, hred⟩ :=
      degree_reduction P h𝒜l hn (by rw [hnn]; exact h𝒜m) hstable
    have h𝒢l : ∀ L ∈ 𝒢, IsLineK L := fun L hL => h𝒜l L (h𝒢𝒜 hL)
    have h𝒢ℒ : 𝒢 ⊆ ℒ := h𝒢𝒜.trans h𝒜ℒ
    -- Step 3: components
    obtain ⟨E, hE𝒢, hEcard, hcomp⟩ := component_bound hL10 P h𝒢l hs
      (fun Pl hPl => (card_filter_le_of_subset h𝒢ℒ _).trans (hpl Pl hPl))
      (fun R hR => (card_filter_le_of_subset h𝒢ℒ _).trans (hreg R hR)) hQ0 hQ𝒢
    -- Step 4: induction on the rich lines `E`
    have hEℒ : E ⊆ ℒ := hE𝒢.trans h𝒢ℒ
    have hd0 : (0 : ℝ) ≤ Q.totalDegree := Nat.cast_nonneg _
    have hd2 : (Q.totalDegree : ℝ) * Q.totalDegree ≤ n / 25 * (n / 25) :=
      mul_self_le_mul_self hd0 hQd
    have hEm : (E.card : ℝ) ≤ m / 4 := by
      rw [sq] at hEcard
      nlinarith
    have hElt : E.card < m := by
      have : (E.card : ℝ) < m := by linarith
      exact_mod_cast this
    have hIH := ih E.card hElt E rfl s hs (fun L hL => hℒ L (hEℒ hL))
      (fun Pl hPl => (card_filter_le_of_subset hEℒ _).trans (hpl Pl hPl))
      (fun R hR => (card_filter_le_of_subset hEℒ _).trans (hreg R hR))
      (pts P E) (fun p hp => (mem_pts.mp hp).2)
    -- Arithmetic
    have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    have hsqE : Real.sqrt E.card ≤ n / 2 := by
      calc Real.sqrt E.card ≤ Real.sqrt ((n / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = n / 2 := Real.sqrt_sq (by linarith)
    have h1 : (E.card : ℝ) * Real.sqrt E.card ≤ m / 4 * (n / 2) :=
      mul_le_mul hEm hsqE (Real.sqrt_nonneg _) (by positivity)
    have h2 : s * E.card ≤ s * (m / 4) := mul_le_mul_of_nonneg_left hEm hs
    have hG : (𝒢.card : ℝ) ≤ m := le_trans (by exact_mod_cast Finset.card_le_card h𝒢𝒜) h𝒜m
    have h3 : (33 * (Q.totalDegree : ℝ) + s) * 𝒢.card ≤ (33 * (n / 25) + s) * m :=
      mul_le_mul (by linarith) hG (Nat.cast_nonneg _) (add_nonneg (by linarith) hs)
    have h4 : (𝒜.card : ℝ) * 𝒜.card / (2 * n) ≤ m * n / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hAA : (𝒜.card : ℝ) * 𝒜.card ≤ m * m :=
        mul_le_mul h𝒜m h𝒜m (Nat.cast_nonneg _) hmR.le
      calc (𝒜.card : ℝ) * 𝒜.card ≤ m * m := hAA
        _ = m * n / 2 * (2 * n) := by rw [← hnn]; ring
    have hmn : 0 ≤ (m : ℝ) * n := mul_nonneg hmR.le hn.le
    have hsm : 0 ≤ s * (m : ℝ) := mul_nonneg hs hmR.le
    linarith

/-- **CPS core bound**: `|P| ≤ 10⁵ (m √m + s m)` for `m` lines with at most `s` in any plane or
regulus. -/
theorem cps_boundK (hL10 : FewRichLinesK 𝕜) (ℒ : Finset LnK) (s : ℝ) (hs : 0 ≤ s)
    (hℒ : ∀ L ∈ ℒ, IsLineK L)
    (hpl : ∀ Pl : LnK, IsPlaneK Pl →
      ((ℒ.filter fun L : LnK => (L : Set 𝕜³) ⊆ (Pl : Set 𝕜³)).card : ℝ) ≤ s)
    (hreg : ∀ R : Set 𝕜³, IsRegulusK R → ((ℒ.filter fun L : LnK => (L : Set 𝕜³) ⊆ R).card : ℝ) ≤ s)
    (P : Finset 𝕜³) (hP : ∀ p ∈ P, 2 ≤ (ℒ.filter fun L => p ∈ L).card) :
    (P.card : ℝ) ≤ 100000 * ((ℒ.card : ℝ) * Real.sqrt ℒ.card + s * ℒ.card) :=
  cps_bound_aux hL10 ℒ.card ℒ rfl s hs hℒ hpl hreg P hP

/-- **CPS L12** (Guth–Katz Theorem 2.10 form), with `K = 2 × 10⁵`, from L10. -/
theorem gk_two_richK (hL10 : FewRichLinesK 𝕜) : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℝ) (ℒ : Finset LnK),
    (∀ L ∈ ℒ, IsLineK L) → (ℒ.card : ℝ) ≤ N ^ 2 →
    (∀ Pl : LnK, IsPlaneK Pl →
      ((ℒ.filter fun L : LnK => (L : Set 𝕜³) ⊆ (Pl : Set 𝕜³)).card : ℝ) ≤ N) →
    (∀ R : Set 𝕜³, IsRegulusK R → ((ℒ.filter fun L : LnK => (L : Set 𝕜³) ⊆ R).card : ℝ) ≤ N) →
    ∀ P : Finset 𝕜³, (∀ p ∈ P, 2 ≤ (ℒ.filter fun L => p ∈ L).card) →
      (P.card : ℝ) ≤ K * N ^ 3 := by
  refine ⟨200000, by norm_num, fun N ℒ hℒ hN hpl hreg P hP => ?_⟩
  obtain ⟨R₀, hR₀⟩ := exists_isRegulus (𝕜 := 𝕜)
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) (hreg R₀ hR₀)
  have h := cps_boundK hL10 ℒ N hN0 hℒ hpl hreg P hP
  have hsq : Real.sqrt ℒ.card ≤ N := by
    calc Real.sqrt ℒ.card ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt hN
      _ = N := Real.sqrt_sq hN0
  have h1 : (ℒ.card : ℝ) * Real.sqrt ℒ.card ≤ N ^ 2 * N :=
    mul_le_mul hN hsq (Real.sqrt_nonneg _) (sq_nonneg N)
  have h2 : N * ℒ.card ≤ N * N ^ 2 := mul_le_mul_of_nonneg_left hN hN0
  have h3 : N ^ 2 * N = N ^ 3 := by ring
  have h4 : N * N ^ 2 = N ^ 3 := by ring
  linarith

end General

/-! ### Real forms -/

lemma richSet_subset {ℒ : Finset Ln3} {L : Ln3} (hL : IsLine3D L)
    (hℒ : ∀ L' ∈ ℒ, IsLine3D L') :
    {p : ℝ³ | p ∈ L ∧ ∃ L' ∈ ℒ, L' ≠ L ∧ p ∈ L'} ⊆
      (((ℒ.erase L).image (meetPt L) : Finset ℝ³) : Set ℝ³) := by
  convert richSet_subsetK hL hℒ

/-- **CPS core bound**: `|P| ≤ 10⁵ (m √m + s m)` for `m` lines with at most `s` in any plane or
regulus. -/
theorem cps_bound (hL10 : FewRichLines) (ℒ : Finset Ln3) (s : ℝ) (hs : 0 ≤ s)
    (hℒ : ∀ L ∈ ℒ, IsLine3D L)
    (hpl : ∀ Pl : Ln3, IsPlane3D Pl →
      ((ℒ.filter fun L : Ln3 => (L : Set ℝ³) ⊆ (Pl : Set ℝ³)).card : ℝ) ≤ s)
    (hreg : ∀ R : Set ℝ³, IsRegulus R → ((ℒ.filter fun L : Ln3 => (L : Set ℝ³) ⊆ R).card : ℝ) ≤ s)
    (P : Finset ℝ³) (hP : ∀ p ∈ P, 2 ≤ (ℒ.filter fun L => p ∈ L).card) :
    (P.card : ℝ) ≤ 100000 * ((ℒ.card : ℝ) * Real.sqrt ℒ.card + s * ℒ.card) :=
  cps_boundK hL10 ℒ s hs hℒ hpl hreg P hP

/-- **CPS L12** (Guth–Katz Theorem 2.10 form), with `K = 2 × 10⁵`, from L10. -/
theorem gk_two_rich (hL10 : FewRichLines) : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℝ) (ℒ : Finset Ln3),
    (∀ L ∈ ℒ, IsLine3D L) → (ℒ.card : ℝ) ≤ N ^ 2 →
    (∀ Pl : Ln3, IsPlane3D Pl →
      ((ℒ.filter fun L : Ln3 => (L : Set ℝ³) ⊆ (Pl : Set ℝ³)).card : ℝ) ≤ N) →
    (∀ R : Set ℝ³, IsRegulus R → ((ℒ.filter fun L : Ln3 => (L : Set ℝ³) ⊆ R).card : ℝ) ≤ N) →
    ∀ P : Finset ℝ³, (∀ p ∈ P, 2 ≤ (ℒ.filter fun L => p ∈ L).card) →
      (P.card : ℝ) ≤ K * N ^ 3 :=
  gk_two_richK hL10

end Erdos655.CPS
