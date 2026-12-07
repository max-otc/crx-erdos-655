module

public import Erdos655.CPS.Induct
public import Erdos655.CPS.RegulusPoly

@[expose] public section

/-!
# CPSC: the bipartite Guth–Katz bound

`bipartite_bound : FewRichLinesK 𝕜 → BipartiteBound 𝕜` over a field `𝕜` of characteristic zero
(de Zeeuw, Lemma `guthkatz`, symmetric form; blueprint §4 with referee item 1).

Strong induction on `|L| + |M|`. The step (`bipartite_step`) takes `a = |L| ≤ b = |M|`, `n = √a`:
1. Prune: lines of `L` with fewer than `75000 b / n` partners in `M` cost `≤ 75000 n b`.
2. Sample `M` (`exists_sample₂`, `ρ = a / (7500 b)`, `N = n`), then L2 at `D = ⌊n / 25⌋`: a nonzero
   `Q` of degree `≤ n / 25` contains every well-hit line of `L`; under-hit lines cost `≤ n b / 2`.
3. A line of `M` off `Z Q` meets at most `deg Q` lines of `L` in `Z Q`: `≤ n b / 25`.
4. `component_bound₂`: least-index classes of the factors of `Q`. Mixed pairs and non-rich lines
   cost `≤ 33 deg Q (|𝒢| + |Mi|)`; plane and regulus classes cost `t` per line of `𝒢 \ EL` and `s`
   per line of `Mi \ EM`; `|EL| ≤ 150 deg² Q` and `|EM| ≤ 150 deg² Q` separately (referee item 1).
5. Induction on `(EL, EM)`, `|EL|, |EM| ≤ 6a/25`. Total `≤ 98,524 n b + t a + s b`.
-/

open Finset

namespace Erdos655.CPS

open scoped Classical

namespace Bipartite

variable {𝕜 : Type*} [Field 𝕜]

set_option hygiene false in
local notation "𝕜³" => Fin 3 → 𝕜
set_option hygiene false in
local notation "LnK" => AffineSubspace 𝕜 (Fin 3 → 𝕜)

/-! ### Meeting pairs as sums -/

/-- Two distinct subspaces that meet. -/
def meets (x y : LnK) : Prop := x ≠ y ∧ ((x : Set 𝕜³) ∩ y).Nonempty

lemma meets_comm {x y : LnK} : meets x y ↔ meets y x := by
  unfold meets
  rw [ne_comm, Set.inter_comm]

lemma meetPairs_eq (L M : Finset LnK) :
    meetPairs L M = (L ×ˢ M).filter fun p => meets p.1 p.2 :=
  filter_congr fun _ _ => Iff.rfl

lemma card_filter_product_left {α : Type*} (A B : Finset α) (p : α × α → Prop)
    [DecidablePred p] :
    ((A ×ˢ B).filter p).card = ∑ x ∈ A, (B.filter fun y => p (x, y)).card := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

lemma card_filter_product_right {α : Type*} (A B : Finset α) (p : α × α → Prop)
    [DecidablePred p] :
    ((A ×ˢ B).filter p).card = ∑ y ∈ B, (A.filter fun x => p (x, y)).card := by
  rw [card_filter, sum_product_right]
  exact sum_congr rfl fun y _ => (card_filter _ _).symm

lemma meetCount_eq_sum_left (L M : Finset LnK) :
    meetCount L M = ∑ ℓ ∈ L, (M.filter fun m => meets ℓ m).card := by
  rw [meetCount, meetPairs_eq]
  exact card_filter_product_left L M (fun p => meets p.1 p.2)

lemma meetCount_eq_sum_right (L M : Finset LnK) :
    meetCount L M = ∑ m ∈ M, (L.filter fun ℓ => meets ℓ m).card := by
  rw [meetCount, meetPairs_eq]
  exact card_filter_product_right L M (fun p => meets p.1 p.2)

lemma meetCount_comm (L M : Finset LnK) : meetCount L M = meetCount M L := by
  rw [meetCount_eq_sum_right L M, meetCount_eq_sum_left M L]
  exact sum_congr rfl fun m _ => congrArg card (filter_congr fun ℓ _ => meets_comm)

lemma pwDisj_mono {F G : Finset LnK} (hG : PwDisj G) (h : F ⊆ G) : PwDisj F :=
  Set.Pairwise.mono (coe_subset.mpr h) hG

/-- `QuadSep` with the filters taken in `L` and `M`. The shared statement filters the images of
`L`, `M` in `Finset (Set 𝕜³)`; `SetLike.coe` is injective, so the counts agree
(`quadSep'_of_quadSep`). -/
def QuadSep' (L M : Finset LnK) (s t : ℝ) : Prop :=
  ∀ q : MvPolynomial (Fin 3) 𝕜, q ≠ 0 → q.totalDegree ≤ 2 →
    ((L.filter fun ℓ : LnK => (ℓ : Set 𝕜³) ⊆ zeroSet q).card : ℝ) < s ∨
    ((M.filter fun m : LnK => (m : Set 𝕜³) ⊆ zeroSet q).card : ℝ) < t

lemma coe_finset_eq_image (L : Finset LnK) :
    (L : Finset (Set 𝕜³)) = L.image fun ℓ : LnK => (ℓ : Set 𝕜³) := by
  simp only [bind_pure_comp, Finset.fmap_def]
  rfl

lemma card_filter_coe (L : Finset LnK) (q : MvPolynomial (Fin 3) 𝕜) :
    ((L : Finset (Set 𝕜³)).filter fun S => S ⊆ zeroSet q).card =
      (L.filter fun ℓ : LnK => (ℓ : Set 𝕜³) ⊆ zeroSet q).card := by
  rw [coe_finset_eq_image, filter_image]
  exact (card_image_of_injective _ SetLike.coe_injective).trans
    (congrArg card (filter_congr fun _ _ => Iff.rfl))

lemma quadSep'_of_quadSep {L M : Finset LnK} {s t : ℝ} (h : QuadSep L M s t) :
    QuadSep' L M s t := by
  intro q hq hd
  rw [← card_filter_coe L q, ← card_filter_coe M q]
  exact h q hq hd

lemma quadSep_symm {L M : Finset LnK} {s t : ℝ} (h : QuadSep' L M s t) : QuadSep' M L t s :=
  fun q hq hd => (h q hq hd).symm

lemma quadSep_mono {L M L' M' : Finset LnK} {s t : ℝ} (h : QuadSep' L M s t) (hL : L' ⊆ L)
    (hM : M' ⊆ M) : QuadSep' L' M' s t := fun q hq hd =>
  (h q hq hd).imp
    (lt_of_le_of_lt (by exact_mod_cast card_le_card (filter_subset_filter _ hL)))
    (lt_of_le_of_lt (by exact_mod_cast card_le_card (filter_subset_filter _ hM)))

/-! ### Disjoint lines through one line (B2) -/

lemma meetPt_mem {x y : LnK} (h : ((x : Set 𝕜³) ∩ y).Nonempty) :
    meetPt x y ∈ (x : Set 𝕜³) ∩ y := by
  rw [meetPt, dif_pos h]
  exact h.some_mem

lemma card_image_meetPt {x : LnK} {F : Finset LnK} (hF : PwDisj F)
    (hmeet : ∀ f ∈ F, ((x : Set 𝕜³) ∩ f).Nonempty) : (F.image (meetPt x)).card = F.card := by
  apply card_image_of_injOn
  intro f hf g hg hfg
  by_contra hne
  have h1 := (meetPt_mem (hmeet f (mem_coe.mp hf))).2
  have h2 := (meetPt_mem (hmeet g (mem_coe.mp hg))).2
  rw [hfg] at h1
  exact Set.disjoint_left.mp (hF hf hg hne) h1 h2

/-- Pairwise disjoint lines meeting a line `x`, each inside some `Z (fac i)`, `i < J`, with
`x ⊄ Z (fac i)`: at most `∑ i < J, deg (fac i)` of them. -/
lemma card_meet_lower {x : LnK} (hx : IsLineK x) {F : Finset LnK} (hF : PwDisj F)
    (hmeet : ∀ f ∈ F, ((x : Set 𝕜³) ∩ f).Nonempty) (fac : ℕ → MvPolynomial (Fin 3) 𝕜) (J : ℕ)
    (hnot : ∀ i < J, ¬ (x : Set 𝕜³) ⊆ zeroSet (fac i))
    (hlow : ∀ f ∈ F, ∃ i < J, (f : Set 𝕜³) ⊆ zeroSet (fac i)) :
    F.card ≤ ∑ i ∈ range J, (fac i).totalDegree := by
  rw [← card_image_meetPt hF hmeet]
  calc (F.image (meetPt x)).card
      ≤ ((range J).biUnion fun i =>
          (F.image (meetPt x)).filter fun p => MvPolynomial.eval p (fac i) = 0).card := by
        apply card_le_card
        intro p hp
        obtain ⟨f, hf, rfl⟩ := mem_image.mp hp
        obtain ⟨i, hi, hfi⟩ := hlow f hf
        exact mem_biUnion.mpr ⟨i, mem_range.mpr hi,
          mem_filter.mpr ⟨hp, mem_zeroSet.mp (hfi (meetPt_mem (hmeet f hf)).2)⟩⟩
    _ ≤ ∑ i ∈ range J, ((F.image (meetPt x)).filter
          fun p => MvPolynomial.eval p (fac i) = 0).card := card_biUnion_le
    _ ≤ ∑ i ∈ range J, (fac i).totalDegree := by
        apply sum_le_sum
        intro i hi
        apply card_inter_le_of_not_subsetK hx (hnot i (mem_range.mp hi))
        intro p hp
        obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
        obtain ⟨f, hf, rfl⟩ := mem_image.mp hp1
        exact ⟨(meetPt_mem (hmeet f hf)).1, hp2⟩

lemma card_meet_le_deg {x : LnK} (hx : IsLineK x) {Q : MvPolynomial (Fin 3) 𝕜}
    (hxQ : ¬ (x : Set 𝕜³) ⊆ zeroSet Q) {F : Finset LnK} (hF : PwDisj F)
    (hmeet : ∀ f ∈ F, ((x : Set 𝕜³) ∩ f).Nonempty) (hFQ : ∀ f ∈ F, (f : Set 𝕜³) ⊆ zeroSet Q) :
    F.card ≤ Q.totalDegree := by
  have h := card_meet_lower hx hF hmeet (fun _ => Q) 1 (fun _ _ => hxQ)
    (fun f hf => ⟨0, Nat.one_pos, hFQ f hf⟩)
  simpa only [sum_range_one] using h

/-! ### Pruning (B3) -/

lemma prune_sum {α β : Type*} (L : Finset α) (H : α → Finset β) {τ a : ℝ} (hτ : 0 ≤ τ)
    (hL : (L.card : ℝ) ≤ a) :
    ∑ x ∈ L, ((H x).card : ℝ) ≤
      ∑ x ∈ L.filter (fun x => τ ≤ ((H x).card : ℝ)), ((H x).card : ℝ) + τ * a := by
  rw [← sum_filter_add_sum_filter_not L (fun x => τ ≤ ((H x).card : ℝ))
    (fun x => ((H x).card : ℝ))]
  have h1 : ∑ x ∈ L.filter (fun x => ¬ τ ≤ ((H x).card : ℝ)), ((H x).card : ℝ) ≤
      ∑ _x ∈ L.filter (fun x => ¬ τ ≤ ((H x).card : ℝ)), τ :=
    sum_le_sum fun x hx => (not_le.mp (mem_filter.mp hx).2).le
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 : ((L.filter (fun x => ¬ τ ≤ ((H x).card : ℝ))).card : ℝ) ≤ a :=
    le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) hL
  have h3 := mul_le_mul_of_nonneg_right h2 hτ
  linarith

/-! ### Components (B7) -/

/-- Pairs `(x, y)` charged to `x`: `y` in a lower class; or the class of `x` is good and `x` is
not rich; or the class is a quadric class marked by `σ`. -/
def charge (j : LnK → ℕ) (good : ℕ → Prop) (r : LnK → Prop) (σ : ℕ → Prop) (x y : LnK) : Prop :=
  j y < j x ∨ (j y = j x ∧ good (j x) ∧ ¬ r x) ∨ (j y = j x ∧ ¬ good (j x) ∧ σ (j x))

/-- One side of the component count: the pairs charged to lines of `A`. -/
lemma side_bound {A B : Finset LnK} {fac : ℕ → MvPolynomial (Fin 3) 𝕜} {k d : ℕ}
    {j : LnK → ℕ} {good : ℕ → Prop} {r : LnK → Prop} {σ : ℕ → Prop} {𝒞 : ℕ → Finset LnK}
    {u : ℝ} (hu : 0 ≤ u) (hA : ∀ x ∈ A, IsLineK x) (hBd : PwDisj B)
    (hsum : ∑ i ∈ range k, (fac i).totalDegree ≤ d) (hjk : ∀ x ∈ A, j x < k)
    (hmin : ∀ x ∈ A, ∀ i < j x, ¬ (x : Set 𝕜³) ⊆ zeroSet (fac i))
    (hBZ : ∀ y ∈ B, (y : Set 𝕜³) ⊆ zeroSet (fac (j y)))
    (hB𝒞 : ∀ y ∈ B, y ∈ 𝒞 (j y)) (h𝒞l : ∀ i, ∀ y ∈ 𝒞 i, IsLineK y)
    (hrich : ∀ x ∈ A, good (j x) → ¬ r x → richOn (𝒞 (j x)) x ≤ 32 * d)
    (hrg : ∀ x ∈ A, r x → good (j x))
    (hσ : ∀ x ∈ A, ¬ good (j x) → σ (j x) → ((B.filter fun y => j y = j x).card : ℝ) < u) :
    ((∑ x ∈ A, (B.filter fun y => meets x y ∧ charge j good r σ x y).card : ℕ) : ℝ) +
      u * (A.filter r).card ≤ (33 * d + u) * A.card := by
  have hper : ∀ x ∈ A, ((B.filter fun y => meets x y ∧ charge j good r σ x y).card : ℝ) +
      (if r x then u else 0) ≤ 33 * d + u := by
    intro x hx
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have h1 : ((B.filter fun y => meets x y ∧ j y < j x).card : ℝ) ≤ d := by
      have h := card_meet_lower (hA x hx) (F := B.filter fun y => meets x y ∧ j y < j x)
        (pwDisj_mono hBd (filter_subset _ _))
        (fun y hy => (mem_filter.mp hy).2.1.2) fac (j x) (hmin x hx)
        (fun y hy => ⟨j y, (mem_filter.mp hy).2.2, hBZ y (mem_filter.mp hy).1⟩)
      have h' : ∑ i ∈ range (j x), (fac i).totalDegree ≤ d :=
        (sum_le_sum_of_subset (range_mono (hjk x hx).le)).trans hsum
      exact_mod_cast h.trans h'
    have h2 : ((B.filter fun y => meets x y ∧ j y = j x ∧ good (j x) ∧ ¬ r x).card : ℝ) ≤
        if r x then (0 : ℝ) else 32 * (d : ℝ) := by
      by_cases hg : good (j x) ∧ ¬ r x
      · rw [if_neg hg.2]
        have hc : (B.filter fun y => meets x y ∧ j y = j x ∧ good (j x) ∧ ¬ r x).card ≤
            32 * d := by
          rw [← card_image_meetPt (x := x) (pwDisj_mono hBd (filter_subset _ _))
            (fun y hy => (mem_filter.mp hy).2.1.2)]
          refine (card_le_richOn (hA x hx) (h𝒞l (j x)) _ ?_).trans (hrich x hx hg.1 hg.2)
          intro p hp
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
          obtain ⟨hyB, hm, hjy, -⟩ := mem_filter.mp hy
          have hpm := meetPt_mem hm.2
          refine ⟨hpm.1, y, ?_, Ne.symm hm.1, hpm.2⟩
          rw [← hjy]
          exact hB𝒞 y hyB
        exact_mod_cast hc
      · have h0 : (B.filter fun y => meets x y ∧ j y = j x ∧ good (j x) ∧ ¬ r x) = ∅ :=
          filter_eq_empty_iff.mpr fun y _ hy => hg hy.2.2
        rw [h0, card_empty, Nat.cast_zero]
        split_ifs <;> positivity
    have h3 : ((B.filter fun y => meets x y ∧ j y = j x ∧ ¬ good (j x) ∧ σ (j x)).card : ℝ) ≤
        if r x then (0 : ℝ) else u := by
      by_cases hg : ¬ good (j x) ∧ σ (j x)
      · have hrx : ¬ r x := fun h => hg.1 (hrg x hx h)
        rw [if_neg hrx]
        have hsub : (B.filter fun y => meets x y ∧ j y = j x ∧ ¬ good (j x) ∧ σ (j x)) ⊆
            B.filter fun y => j y = j x := fun y hy =>
          mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2.1⟩
        refine le_trans ?_ (hσ x hx hg.1 hg.2).le
        exact_mod_cast card_le_card hsub
      · have h0 : (B.filter fun y => meets x y ∧ j y = j x ∧ ¬ good (j x) ∧ σ (j x)) = ∅ :=
          filter_eq_empty_iff.mpr fun y _ hy => hg hy.2.2
        rw [h0, card_empty, Nat.cast_zero]
        split_ifs
        exacts [le_rfl, hu]
    have hsub : (B.filter fun y => meets x y ∧ charge j good r σ x y) ⊆
        ((B.filter fun y => meets x y ∧ j y < j x) ∪
          (B.filter fun y => meets x y ∧ j y = j x ∧ good (j x) ∧ ¬ r x)) ∪
          (B.filter fun y => meets x y ∧ j y = j x ∧ ¬ good (j x) ∧ σ (j x)) := by
      intro y hy
      obtain ⟨hyB, hm, hc⟩ := mem_filter.mp hy
      unfold charge at hc
      rcases hc with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hyB, hm, h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hyB, hm, h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hyB, hm, h⟩)
    have hcard : ((B.filter fun y => meets x y ∧ charge j good r σ x y).card : ℝ) ≤
        ((B.filter fun y => meets x y ∧ j y < j x).card : ℝ) +
        ((B.filter fun y => meets x y ∧ j y = j x ∧ good (j x) ∧ ¬ r x).card : ℝ) +
        ((B.filter fun y => meets x y ∧ j y = j x ∧ ¬ good (j x) ∧ σ (j x)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    by_cases hrx : r x
    · rw [if_pos hrx] at h2 h3 ⊢
      linarith
    · rw [if_neg hrx] at h2 h3 ⊢
      linarith
  have hsumx := sum_le_sum hper
  have e1 : ∑ x ∈ A, (if r x then u else 0) = u * (A.filter r).card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have e2 : ∑ _x ∈ A, ((33 : ℝ) * d + u) = (33 * d + u) * A.card := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_add_distrib, e1, e2] at hsumx
  push_cast
  linarith

variable [CharZero 𝕜]

lemma exists_quad_of_not_good {f : MvPolynomial (Fin 3) 𝕜} (hf : Irreducible f)
    (h : ¬ (f.totalDegree ≠ 1 ∧ ¬ ∃ R : Set 𝕜³, IsRegulusK R ∧ zeroSet f = R)) :
    ∃ q : MvPolynomial (Fin 3) 𝕜, q ≠ 0 ∧ q.totalDegree ≤ 2 ∧ zeroSet f ⊆ zeroSet q := by
  rcases not_and_or.mp h with h1 | h2
  · have h1' := not_not.mp h1
    exact ⟨f, hf.ne_zero, by omega, subset_rfl⟩
  · obtain ⟨R, hR, hRe⟩ := not_not.mp h2
    obtain ⟨q, hq0, hqd, hRq⟩ := hR.exists_poly
    exact ⟨q, hq0, hqd, fun p hp => by rw [hRe, hRq] at hp; exact hp⟩

/-- **B7** (referee item 1: per-side bounds on `EL`, `EM`). -/
lemma component_bound₂ (hL10 : FewRichLinesK 𝕜) {Q : MvPolynomial (Fin 3) 𝕜} (hQ : Q ≠ 0)
    {𝒢 Mi : Finset LnK} (h𝒢l : ∀ ℓ ∈ 𝒢, IsLineK ℓ) (hMil : ∀ m ∈ Mi, IsLineK m)
    (h𝒢Q : ∀ ℓ ∈ 𝒢, (ℓ : Set 𝕜³) ⊆ zeroSet Q) (hMiQ : ∀ m ∈ Mi, (m : Set 𝕜³) ⊆ zeroSet Q)
    (h𝒢d : PwDisj 𝒢) (hMid : PwDisj Mi) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsep : QuadSep' 𝒢 Mi s t) :
    ∃ EL ⊆ 𝒢, ∃ EM ⊆ Mi, (EL.card : ℝ) ≤ 150 * (Q.totalDegree : ℝ) ^ 2 ∧
      (EM.card : ℝ) ≤ 150 * (Q.totalDegree : ℝ) ^ 2 ∧
      (meetCount 𝒢 Mi : ℝ) + t * EL.card + s * EM.card ≤
        meetCount EL EM + 33 * Q.totalDegree * (𝒢.card + Mi.card) + t * 𝒢.card + s * Mi.card := by
  obtain ⟨fac, k, hirr, hsum, hcov⟩ := exists_factor_list hQ
  have h𝒰l : ∀ x ∈ 𝒢 ∪ Mi, IsLineK x := fun x hx => by
    rcases mem_union.mp hx with h | h
    exacts [h𝒢l x h, hMil x h]
  have h𝒰Q : ∀ x ∈ 𝒢 ∪ Mi, (x : Set 𝕜³) ⊆ zeroSet Q := fun x hx => by
    rcases mem_union.mp hx with h | h
    exacts [h𝒢Q x h, hMiQ x h]
  obtain ⟨j, hj⟩ := exists_least_index (𝒢 ∪ Mi)
    (fun x i => i < k ∧ (x : Set 𝕜³) ⊆ zeroSet (fac i)) fun x hx => hcov x (h𝒰l x hx) (h𝒰Q x hx)
  have hjk : ∀ x ∈ 𝒢 ∪ Mi, j x < k := fun x hx => (hj x hx).1.1
  have hjZ : ∀ x ∈ 𝒢 ∪ Mi, (x : Set 𝕜³) ⊆ zeroSet (fac (j x)) := fun x hx => (hj x hx).1.2
  have hjmin : ∀ x ∈ 𝒢 ∪ Mi, ∀ i < j x, ¬ (x : Set 𝕜³) ⊆ zeroSet (fac i) :=
    fun x hx i hi hsub => (hj x hx).2 i hi ⟨hi.trans (hjk x hx), hsub⟩
  have hdeg : ∀ i < k, (fac i).totalDegree ≤ Q.totalDegree := fun i hi =>
    le_trans (single_le_sum (f := fun i => (fac i).totalDegree) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hi)) hsum
  obtain ⟨good, hgood⟩ : ∃ g : ℕ → Prop, g = fun i => (fac i).totalDegree ≠ 1 ∧
      ¬ ∃ R : Set 𝕜³, IsRegulusK R ∧ zeroSet (fac i) = R := ⟨_, rfl⟩
  obtain ⟨𝒞, h𝒞⟩ : ∃ C : ℕ → Finset LnK, C = fun i => (𝒢 ∪ Mi).filter fun x => j x = i :=
    ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : LnK → Prop, r = fun x => good (j x) ∧
      32 * (fac (j x)).totalDegree < richOn (𝒞 (j x)) x := ⟨_, rfl⟩
  obtain ⟨σM, hσM⟩ : ∃ σ : ℕ → Prop,
      σ = fun i => ((𝒢.filter fun x => j x = i).card : ℝ) < s := ⟨_, rfl⟩
  obtain ⟨σL, hσL⟩ : ∃ σ : ℕ → Prop, σ = fun i => ¬ σM i := ⟨_, rfl⟩
  have hmem𝒞 : ∀ x ∈ 𝒢 ∪ Mi, x ∈ 𝒞 (j x) := fun x hx => by
    rw [h𝒞]
    exact mem_filter.mpr ⟨hx, rfl⟩
  have h𝒞l : ∀ i, ∀ y ∈ 𝒞 i, IsLineK y := fun i y hy => by
    rw [h𝒞] at hy
    exact h𝒰l y (mem_filter.mp hy).1
  have hrg : ∀ x, r x → good (j x) := fun x h => by
    rw [hr] at h
    exact h.1
  have hrich : ∀ x ∈ 𝒢 ∪ Mi, good (j x) → ¬ r x →
      richOn (𝒞 (j x)) x ≤ 32 * Q.totalDegree := by
    intro x hx hg hnr
    have h1 : ¬ 32 * (fac (j x)).totalDegree < richOn (𝒞 (j x)) x := fun h =>
      hnr (by rw [hr]; exact ⟨hg, h⟩)
    exact (not_lt.mp h1).trans (Nat.mul_le_mul_left _ (hdeg _ (hjk x hx)))
  -- quadric classes
  have hquad : ∀ i < k, ¬ good i → ((𝒢.filter fun x => j x = i).card : ℝ) < s ∨
      ((Mi.filter fun x => j x = i).card : ℝ) < t := by
    intro i hi hng
    rw [hgood] at hng
    obtain ⟨q, hq0, hqd, hZq⟩ := exists_quad_of_not_good (hirr i hi) hng
    have hsub : ∀ F : Finset LnK, (∀ x ∈ F, x ∈ 𝒢 ∪ Mi) →
        F.filter (fun x => j x = i) ⊆ F.filter fun x : LnK => (x : Set 𝕜³) ⊆ zeroSet q := by
      intro F hF x hx
      obtain ⟨hxF, hjx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hxF, ?_⟩
      have h1 := hjZ x (hF x hxF)
      rw [hjx] at h1
      exact h1.trans hZq
    rcases hsep q hq0 hqd with h | h
    · left
      exact lt_of_le_of_lt
        (by exact_mod_cast card_le_card (hsub 𝒢 fun x hx => mem_union_left _ hx)) h
    · right
      exact lt_of_le_of_lt
        (by exact_mod_cast card_le_card (hsub Mi fun x hx => mem_union_right _ hx)) h
  -- rich lines
  have hU : ((𝒢 ∪ Mi).filter r).card ≤ 150 * Q.totalDegree ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := j) (s := (𝒢 ∪ Mi).filter r) (t := range k)
      fun x hx => mem_coe.mpr (mem_range.mpr (hjk x (mem_filter.mp (mem_coe.mp hx)).1))]
    have hcl : ∀ i ∈ range k, (((𝒢 ∪ Mi).filter r).filter fun x => j x = i).card ≤
        150 * (fac i).totalDegree ^ 2 := by
      intro i hi
      have hik := mem_range.mp hi
      by_cases hg : good i
      · have hg' := hg
        rw [hgood] at hg'
        refine (card_le_card ?_).trans (hL10 (fac i) (hirr i hik) hg'.1 hg'.2 (𝒞 i) ?_)
        · intro x hx
          obtain ⟨hx1, hjx⟩ := mem_filter.mp hx
          obtain ⟨hx𝒰, hxr⟩ := mem_filter.mp hx1
          simp only [hr] at hxr
          subst hjx
          exact mem_filter.mpr ⟨hmem𝒞 x hx𝒰, hxr.2⟩
        · intro x hx
          refine ⟨h𝒞l i x hx, ?_⟩
          rw [h𝒞] at hx
          obtain ⟨hx𝒰, hjx⟩ := mem_filter.mp hx
          rw [← hjx]
          exact hjZ x hx𝒰
      · have h0 : (((𝒢 ∪ Mi).filter r).filter fun x => j x = i) = ∅ := by
          refine filter_eq_empty_iff.mpr fun x hx hjx => hg ?_
          rw [← hjx]
          exact hrg x (mem_filter.mp hx).2
        rw [h0, card_empty]
        exact Nat.zero_le _
    calc ∑ i ∈ range k, (((𝒢 ∪ Mi).filter r).filter fun x => j x = i).card
        ≤ ∑ i ∈ range k, 150 * (fac i).totalDegree ^ 2 := sum_le_sum hcl
      _ = 150 * ∑ i ∈ range k, (fac i).totalDegree ^ 2 := (mul_sum _ _ _).symm
      _ ≤ 150 * Q.totalDegree ^ 2 := by
        apply Nat.mul_le_mul_left
        calc ∑ i ∈ range k, (fac i).totalDegree ^ 2
            ≤ ∑ i ∈ range k, (fac i).totalDegree * Q.totalDegree :=
              sum_le_sum fun i hi => by
                rw [sq]
                exact Nat.mul_le_mul_left _ (hdeg i (mem_range.mp hi))
          _ = (∑ i ∈ range k, (fac i).totalDegree) * Q.totalDegree := (sum_mul _ _ _).symm
          _ ≤ Q.totalDegree * Q.totalDegree := Nat.mul_le_mul_right _ hsum
          _ = Q.totalDegree ^ 2 := (sq _).symm
  refine ⟨𝒢.filter r, filter_subset _ _, Mi.filter r, filter_subset _ _, ?_, ?_, ?_⟩
  · exact_mod_cast (card_le_card (filter_subset_filter r subset_union_left)).trans hU
  · exact_mod_cast (card_le_card (filter_subset_filter r subset_union_right)).trans hU
  -- pairs
  have hcover : meetPairs 𝒢 Mi ⊆ (meetPairs (𝒢.filter r) (Mi.filter r) ∪
      (𝒢 ×ˢ Mi).filter (fun p => meets p.1 p.2 ∧ charge j good r σL p.1 p.2)) ∪
      (𝒢 ×ˢ Mi).filter (fun p => meets p.1 p.2 ∧ charge j good r σM p.2 p.1) := by
    intro p hp
    rw [meetPairs_eq, mem_filter, mem_product] at hp
    obtain ⟨⟨hℓ, hm⟩, hmeet⟩ := hp
    have hXL : charge j good r σL p.1 p.2 → p ∈ (meetPairs (𝒢.filter r) (Mi.filter r) ∪
        (𝒢 ×ˢ Mi).filter (fun p => meets p.1 p.2 ∧ charge j good r σL p.1 p.2)) ∪
        (𝒢 ×ˢ Mi).filter (fun p => meets p.1 p.2 ∧ charge j good r σM p.2 p.1) := fun h =>
      mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hℓ, hm⟩, hmeet, h⟩))
    have hXM : charge j good r σM p.2 p.1 → p ∈ (meetPairs (𝒢.filter r) (Mi.filter r) ∪
        (𝒢 ×ˢ Mi).filter (fun p => meets p.1 p.2 ∧ charge j good r σL p.1 p.2)) ∪
        (𝒢 ×ˢ Mi).filter (fun p => meets p.1 p.2 ∧ charge j good r σM p.2 p.1) := fun h =>
      mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hℓ, hm⟩, hmeet, h⟩)
    rcases lt_trichotomy (j p.1) (j p.2) with hlt | heq | hgt
    · exact hXM (Or.inl hlt)
    · by_cases hg : good (j p.1)
      · by_cases hr1 : r p.1
        · by_cases hr2 : r p.2
          · refine mem_union_left _ (mem_union_left _ ?_)
            rw [meetPairs_eq]
            exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hℓ, hr1⟩,
              mem_filter.mpr ⟨hm, hr2⟩⟩, hmeet⟩
          · exact hXM (Or.inr (Or.inl ⟨heq, heq ▸ hg, hr2⟩))
        · exact hXL (Or.inr (Or.inl ⟨heq.symm, hg, hr1⟩))
      · by_cases hσ : σM (j p.1)
        · exact hXM (Or.inr (Or.inr ⟨heq, heq ▸ hg, heq ▸ hσ⟩))
        · exact hXL (Or.inr (Or.inr ⟨heq.symm, hg, by rw [hσL]; exact hσ⟩))
    · exact hXL (Or.inl hgt)
  have eXL : ((𝒢 ×ˢ Mi).filter (fun p => meets p.1 p.2 ∧ charge j good r σL p.1 p.2)).card =
      ∑ x ∈ 𝒢, (Mi.filter fun y => meets x y ∧ charge j good r σL x y).card :=
    card_filter_product_left 𝒢 Mi (fun p => meets p.1 p.2 ∧ charge j good r σL p.1 p.2)
  have eXM : ((𝒢 ×ˢ Mi).filter (fun p => meets p.1 p.2 ∧ charge j good r σM p.2 p.1)).card =
      ∑ y ∈ Mi, (𝒢.filter fun x => meets y x ∧ charge j good r σM y x).card := by
    rw [card_filter_product_right]
    refine sum_congr rfl fun y _ => congrArg card (filter_congr fun x _ => ?_)
    exact and_congr meets_comm Iff.rfl
  have hXL := side_bound (A := 𝒢) (B := Mi) (fac := fac) (k := k) (d := Q.totalDegree) (j := j)
    (good := good) (r := r) (σ := σL) (𝒞 := 𝒞) (u := t) ht h𝒢l hMid hsum
    (fun x hx => hjk x (mem_union_left _ hx)) (fun x hx => hjmin x (mem_union_left _ hx))
    (fun y hy => hjZ y (mem_union_right _ hy)) (fun y hy => hmem𝒞 y (mem_union_right _ hy)) h𝒞l
    (fun x hx => hrich x (mem_union_left _ hx)) (fun x _ => hrg x)
    (fun x hx hng hσ => by
      simp only [hσL, hσM] at hσ
      rcases hquad (j x) (hjk x (mem_union_left _ hx)) hng with h | h
      · exact absurd h hσ
      · exact h)
  have hXM := side_bound (A := Mi) (B := 𝒢) (fac := fac) (k := k) (d := Q.totalDegree) (j := j)
    (good := good) (r := r) (σ := σM) (𝒞 := 𝒞) (u := s) hs hMil h𝒢d hsum
    (fun x hx => hjk x (mem_union_right _ hx)) (fun x hx => hjmin x (mem_union_right _ hx))
    (fun y hy => hjZ y (mem_union_left _ hy)) (fun y hy => hmem𝒞 y (mem_union_left _ hy)) h𝒞l
    (fun x hx => hrich x (mem_union_right _ hx)) (fun x _ => hrg x)
    (fun x _ _ hσ => by
      simp only [hσM] at hσ
      exact hσ)
  have h1 : meetCount 𝒢 Mi ≤ meetCount (𝒢.filter r) (Mi.filter r) +
      ∑ x ∈ 𝒢, (Mi.filter fun y => meets x y ∧ charge j good r σL x y).card +
      ∑ y ∈ Mi, (𝒢.filter fun x => meets y x ∧ charge j good r σM y x).card := by
    rw [← eXL, ← eXM]
    exact (card_le_card hcover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h1' : (meetCount 𝒢 Mi : ℝ) ≤ meetCount (𝒢.filter r) (Mi.filter r) +
      ((∑ x ∈ 𝒢, (Mi.filter fun y => meets x y ∧ charge j good r σL x y).card : ℕ) : ℝ) +
      ((∑ y ∈ Mi, (𝒢.filter fun x => meets y x ∧ charge j good r σM y x).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  linarith

/-! ### The induction (B8) -/

lemma rho_tau {a b n : ℝ} (hb : 0 < b) (hn : 0 < n) (hnn : n * n = a) :
    a / (7500 * b) * (75000 * b / n) = 10 * n := by
  subst hnn
  rw [div_mul_div_comm, div_eq_iff (mul_pos (mul_pos (by norm_num) hb) hn).ne']
  ring

set_option maxHeartbeats 800000 in
/-- **B8, one step** for `|L| ≤ |M|`, from the bound on smaller pairs `L' ⊆ L`, `M' ⊆ M`. -/
theorem bipartite_step (hL10 : FewRichLinesK 𝕜) {L M : Finset LnK} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hL : ∀ ℓ ∈ L, IsLineK ℓ) (hM : ∀ m ∈ M, IsLineK m) (hLd : PwDisj L)
    (hMd : PwDisj M) (hsep : QuadSep' L M s t) (hab : L.card ≤ M.card)
    (ih : ∀ L' ⊆ L, ∀ M' ⊆ M, L'.card + M'.card < L.card + M.card →
      (meetCount L' M' : ℝ) ≤
        100000 * (Real.sqrt L'.card * M'.card + L'.card * Real.sqrt M'.card) +
          (t * L'.card + s * M'.card)) :
    (meetCount L M : ℝ) ≤ 100000 * (Real.sqrt L.card * M.card + L.card * Real.sqrt M.card) +
      (t * L.card + s * M.card) := by
  rcases Nat.eq_zero_or_pos L.card with h0 | hpos
  · have hL0 : L = ∅ := card_eq_zero.mp h0
    have hmc : meetCount L M = 0 := by
      rw [meetCount_eq_sum_left, hL0, sum_empty]
    have hpos0 : (0 : ℝ) ≤ 100000 * (Real.sqrt L.card * M.card + L.card * Real.sqrt M.card) := by
      positivity
    have hta : 0 ≤ t * (L.card : ℝ) := mul_nonneg ht (Nat.cast_nonneg _)
    have hsb : 0 ≤ s * (M.card : ℝ) := mul_nonneg hs (Nat.cast_nonneg _)
    rw [hmc, Nat.cast_zero]
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = L.card := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = M.card := ⟨_, rfl⟩
  have hLa : (L.card : ℝ) = a := ha.symm
  have hMb : (M.card : ℝ) = b := hb.symm
  have ha1 : 1 ≤ a := by rw [ha]; exact_mod_cast hpos
  have hab' : a ≤ b := by rw [ha, hb]; exact_mod_cast hab
  have hb0 : 0 < b := by linarith
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = Real.sqrt a := ⟨_, rfl⟩
  have hn : 0 < n := by rw [hn_def]; exact Real.sqrt_pos.mpr (by linarith)
  have hnn : n * n = a := by rw [hn_def]; exact Real.mul_self_sqrt (by linarith)
  rw [hLa, hMb, ← hn_def]
  -- partners
  obtain ⟨H, hH_def⟩ : ∃ H : LnK → Finset LnK, H = fun ℓ => M.filter fun m => meets ℓ m :=
    ⟨_, rfl⟩
  have hHM : ∀ ℓ, H ℓ ⊆ M := fun ℓ => by rw [hH_def]; exact filter_subset _ _
  have hHmeet : ∀ ℓ, ∀ f ∈ H ℓ, ((ℓ : Set 𝕜³) ∩ f).Nonempty := fun ℓ f hf => by
    rw [hH_def] at hf
    exact (mem_filter.mp hf).2.2
  have hmc : ∀ L' : Finset LnK, (meetCount L' M : ℝ) = ∑ ℓ ∈ L', ((H ℓ).card : ℝ) := fun L' => by
    simp only [hH_def, meetCount_eq_sum_left, Nat.cast_sum]
  -- Step 1: pruning
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Finset LnK,
      𝒜 = L.filter fun ℓ => 75000 * b / n ≤ ((H ℓ).card : ℝ) := ⟨_, rfl⟩
  have h𝒜L : 𝒜 ⊆ L := by rw [h𝒜]; exact filter_subset _ _
  have h𝒜a : (𝒜.card : ℝ) ≤ a := by rw [← hLa]; exact_mod_cast card_le_card h𝒜L
  have hτ0 : 0 ≤ 75000 * b / n := div_nonneg (by linarith) hn.le
  have hprune : (meetCount L M : ℝ) ≤ meetCount 𝒜 M + 75000 * (n * b) := by
    have hτa : 75000 * b / n * a = 75000 * (n * b) := by
      rw [← hnn, div_mul_eq_mul_div, div_eq_iff hn.ne']
      ring
    have h := prune_sum L H hτ0 (le_of_eq hLa)
    rw [hmc L, hmc 𝒜, h𝒜]
    linarith
  -- Step 2: sampling and degree reduction
  have hρ : 0 < a / (7500 * b) ∧ a / (7500 * b) ≤ 1 :=
    ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hH10 : ∀ ℓ ∈ 𝒜, 10 * n ≤ a / (7500 * b) * ((H ℓ).card : ℝ) := by
    intro ℓ hℓ
    rw [h𝒜] at hℓ
    have h2 := mul_le_mul_of_nonneg_left (mem_filter.mp hℓ).2 hρ.1.le
    rw [rho_tau hb0 hn hnn] at h2
    exact h2
  obtain ⟨S, hSM, hScard, hbad⟩ :=
    exists_sample₂ H (I := 𝒜) (U := M) hρ hn (fun ℓ _ => hHM ℓ) hH10
  rw [hMb] at hScard
  obtain ⟨bad, hbad_def⟩ : ∃ bad : Finset LnK,
      bad = 𝒜.filter fun i => ((H i ∩ S).card : ℝ) < n := ⟨_, rfl⟩
  rw [← hbad_def] at hbad
  have hbadn : (bad.card : ℝ) ≤ n / 2 := by
    refine hbad.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hD_le : ((⌊n / 25⌋₊ : ℕ) : ℝ) ≤ n / 25 := Nat.floor_le (div_nonneg hn.le (by norm_num))
  have hS6 : 6 * (S.card : ℝ) ≤ n / 25 * (n / 25) := by
    have e : a / (7500 * b) * b = a / 7500 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hb0.ne']
    linarith
  obtain ⟨Q, hQ0, hQdeg, hQS⟩ :=
    exists_poly_vanishing_affineLinesK ⌊n / 25⌋₊ S (fun m hm => hM m (hSM hm)) (count_ok hn hS6)
  have hQd : (Q.totalDegree : ℝ) ≤ n / 25 := le_trans (by exact_mod_cast hQdeg) hD_le
  have hd0 : (0 : ℝ) ≤ Q.totalDegree := Nat.cast_nonneg _
  obtain ⟨𝒢, h𝒢_def⟩ : ∃ G : Finset LnK, G = 𝒜 \ bad := ⟨_, rfl⟩
  have h𝒢L : 𝒢 ⊆ L := by rw [h𝒢_def]; exact sdiff_subset.trans h𝒜L
  have h𝒢l : ∀ ℓ ∈ 𝒢, IsLineK ℓ := fun ℓ hℓ => hL ℓ (h𝒢L hℓ)
  have h𝒢d : PwDisj 𝒢 := pwDisj_mono hLd h𝒢L
  have h𝒢Q : ∀ ℓ ∈ 𝒢, (ℓ : Set 𝕜³) ⊆ zeroSet Q := by
    intro ℓ hℓ
    rw [h𝒢_def] at hℓ
    obtain ⟨hℓ𝒜, hℓb⟩ := mem_sdiff.mp hℓ
    have hnb : ¬ ((H ℓ ∩ S).card : ℝ) < n := fun h =>
      hℓb (by rw [hbad_def]; exact mem_filter.mpr ⟨hℓ𝒜, h⟩)
    by_contra hsub
    have hle := card_meet_le_deg (hL ℓ (h𝒜L hℓ𝒜)) hsub (F := H ℓ ∩ S)
      (pwDisj_mono hMd (inter_subset_left.trans (hHM ℓ)))
      (fun f hf => hHmeet ℓ f (mem_inter.mp hf).1) (fun f hf => hQS f (mem_inter.mp hf).2)
    have h1 : ((H ℓ ∩ S).card : ℝ) ≤ n / 25 := le_trans (by exact_mod_cast hle) hQd
    linarith [not_lt.mp hnb]
  -- under-hit lines
  have hunder : (meetCount 𝒜 M : ℝ) ≤ meetCount 𝒢 M + n / 2 * b := by
    have hbad𝒜 : bad ⊆ 𝒜 := by rw [hbad_def]; exact filter_subset _ _
    rw [hmc 𝒜, hmc 𝒢, ← sum_sdiff hbad𝒜, ← h𝒢_def]
    have h1 : ∑ ℓ ∈ bad, ((H ℓ).card : ℝ) ≤ bad.card * b := by
      calc ∑ ℓ ∈ bad, ((H ℓ).card : ℝ) ≤ ∑ _ℓ ∈ bad, b :=
            sum_le_sum fun ℓ _ => by rw [← hMb]; exact_mod_cast card_le_card (hHM ℓ)
        _ = bad.card * b := by rw [sum_const, nsmul_eq_mul]
    have h2 : (bad.card : ℝ) * b ≤ n / 2 * b := mul_le_mul_of_nonneg_right hbadn hb0.le
    linarith
  -- Step 3: lines of `M` off `Z Q`
  obtain ⟨Mi, hMi_def⟩ : ∃ X : Finset LnK, X = M.filter fun m : LnK => (m : Set 𝕜³) ⊆ zeroSet Q :=
    ⟨_, rfl⟩
  have hMiM : Mi ⊆ M := by rw [hMi_def]; exact filter_subset _ _
  have hMil : ∀ m ∈ Mi, IsLineK m := fun m hm => hM m (hMiM hm)
  have hMiQ : ∀ m ∈ Mi, (m : Set 𝕜³) ⊆ zeroSet Q := fun m hm => by
    rw [hMi_def] at hm
    exact (mem_filter.mp hm).2
  have hsplitN : meetCount 𝒢 M ≤ meetCount 𝒢 Mi +
      (M.filter fun m : LnK => ¬ (m : Set 𝕜³) ⊆ zeroSet Q).card * Q.totalDegree := by
    rw [meetCount_eq_sum_right 𝒢 M, meetCount_eq_sum_right 𝒢 Mi, hMi_def,
      ← sum_filter_add_sum_filter_not M (fun m : LnK => (m : Set 𝕜³) ⊆ zeroSet Q)]
    apply Nat.add_le_add_left
    have h := sum_le_card_nsmul (M.filter fun m : LnK => ¬ (m : Set 𝕜³) ⊆ zeroSet Q)
      (fun m => (𝒢.filter fun ℓ => meets ℓ m).card) Q.totalDegree (by
        intro m hm
        obtain ⟨hmM, hmQ⟩ := mem_filter.mp hm
        refine card_meet_le_deg (hM m hmM) hmQ (pwDisj_mono h𝒢d (filter_subset _ _)) ?_
          fun f hf => h𝒢Q f (mem_filter.mp hf).1
        intro f hf
        rw [Set.inter_comm]
        exact (mem_filter.mp hf).2.2)
    rwa [smul_eq_mul] at h
  have hsplit : (meetCount 𝒢 M : ℝ) ≤ meetCount 𝒢 Mi + n / 25 * b := by
    have h1 : (meetCount 𝒢 M : ℝ) ≤ meetCount 𝒢 Mi +
        ((M.filter fun m : LnK => ¬ (m : Set 𝕜³) ⊆ zeroSet Q).card : ℝ) * Q.totalDegree := by
      exact_mod_cast hsplitN
    have h2 : ((M.filter fun m : LnK => ¬ (m : Set 𝕜³) ⊆ zeroSet Q).card : ℝ) * Q.totalDegree ≤
        b * (n / 25) :=
      mul_le_mul (by rw [← hMb]; exact_mod_cast card_le_card (filter_subset _ _)) hQd hd0
        hb0.le
    linarith
  -- Step 4: components
  obtain ⟨EL, hEL𝒢, EM, hEMMi, hELc, hEMc, hcomp⟩ := component_bound₂ hL10 hQ0 h𝒢l hMil h𝒢Q
    hMiQ h𝒢d (pwDisj_mono hMd hMiM) hs ht (quadSep_mono hsep h𝒢L hMiM)
  -- Step 5: induction on `(EL, EM)`
  have hd2 : (Q.totalDegree : ℝ) ^ 2 ≤ a / 625 := by
    have h := mul_self_le_mul_self hd0 hQd
    rw [sq]
    linarith
  have hEL : (EL.card : ℝ) ≤ 6 * a / 25 := by linarith
  have hEM : (EM.card : ℝ) ≤ 6 * a / 25 := by linarith
  have hlt : EL.card + EM.card < L.card + M.card := by
    have h : (EL.card : ℝ) + EM.card < L.card + M.card := by rw [hLa, hMb]; linarith
    exact_mod_cast h
  have hIH := ih EL (hEL𝒢.trans h𝒢L) EM (hEMMi.trans hMiM) hlt
  -- arithmetic
  have hsq : ∀ e : ℝ, e ≤ 6 * a / 25 → Real.sqrt e ≤ 49 / 100 * n := by
    intro e he
    have e2 : (49 / 100 * n) ^ 2 = 2401 / 10000 * (n * n) := by ring
    calc Real.sqrt e ≤ Real.sqrt ((49 / 100 * n) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 49 / 100 * n := Real.sqrt_sq (by linarith)
  have hp1 : Real.sqrt EL.card * EM.card ≤ 49 / 100 * n * (6 * a / 25) :=
    mul_le_mul (hsq _ hEL) hEM (Nat.cast_nonneg _) (by linarith)
  have hp2 : (EL.card : ℝ) * Real.sqrt EM.card ≤ 6 * a / 25 * (49 / 100 * n) :=
    mul_le_mul hEL (hsq _ hEM) (Real.sqrt_nonneg _) (by linarith)
  have hna : n * a ≤ n * b := mul_le_mul_of_nonneg_left hab' hn.le
  have h𝒢a : (𝒢.card : ℝ) ≤ a := by rw [← hLa]; exact_mod_cast card_le_card h𝒢L
  have hMib : (Mi.card : ℝ) ≤ b := by rw [← hMb]; exact_mod_cast card_le_card hMiM
  have h33 : (Q.totalDegree : ℝ) * (𝒢.card + Mi.card) ≤ n / 25 * (a + b) :=
    mul_le_mul hQd (by linarith) (by positivity) (by linarith)
  have ht𝒢 : t * (𝒢.card : ℝ) ≤ t * a := mul_le_mul_of_nonneg_left h𝒢a ht
  have hsMi : s * (Mi.card : ℝ) ≤ s * b := mul_le_mul_of_nonneg_left hMib hs
  have hasb : 0 ≤ a * Real.sqrt b := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hnb : 0 ≤ n * b := mul_nonneg hn.le hb0.le
  linarith

end Bipartite

open Bipartite

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Main induction** (strong induction on `|L| + |M|`). -/
theorem bipartite_aux (hL10 : FewRichLinesK 𝕜) (N : ℕ) :
    ∀ L M : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜)), L.card + M.card = N → ∀ s t : ℝ,
      0 ≤ s → 0 ≤ t → (∀ ℓ ∈ L, IsLineK ℓ) → (∀ m ∈ M, IsLineK m) → PwDisj L → PwDisj M →
      QuadSep' L M s t →
      (meetCount L M : ℝ) ≤ 100000 * (Real.sqrt L.card * M.card + L.card * Real.sqrt M.card) +
        (t * L.card + s * M.card) := by
  refine Nat.strong_induction_on N ?_
  intro N ih L M hN s t hs ht hL hM hLd hMd hsep
  rcases le_total L.card M.card with hab | hba
  · exact bipartite_step hL10 hs ht hL hM hLd hMd hsep hab fun L' hL' M' hM' hlt =>
      ih _ (by omega) L' M' rfl s t hs ht (fun ℓ hℓ => hL ℓ (hL' hℓ)) (fun m hm => hM m (hM' hm))
        (pwDisj_mono hLd hL') (pwDisj_mono hMd hM') (quadSep_mono hsep hL' hM')
  · have h := bipartite_step hL10 ht hs hM hL hMd hLd (quadSep_symm hsep) hba
      fun L' hL' M' hM' hlt =>
      ih _ (by omega) L' M' rfl t s ht hs (fun ℓ hℓ => hM ℓ (hL' hℓ)) (fun m hm => hL m (hM' hm))
        (pwDisj_mono hMd hL') (pwDisj_mono hLd hM') (quadSep_mono (quadSep_symm hsep) hL' hM')
    rw [meetCount_comm]
    linarith

/-- **Bipartite Guth–Katz** (de Zeeuw, Lemma `guthkatz`) over a field of characteristic zero,
from L10 (`FewRichLinesK 𝕜`). -/
theorem bipartite_bound (hL10 : FewRichLinesK 𝕜) : BipartiteBound 𝕜 :=
  fun L M s t hs ht hL hM hLd hMd hsep =>
    bipartite_aux hL10 _ L M rfl s t hs ht hL hM hLd hMd (quadSep'_of_quadSep hsep)

end Erdos655.CPS
