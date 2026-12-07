module

public import Erdos655.PTS.Basic

@[expose] public section

open Filter Finset EuclideanGeometry MeasureTheory

namespace Erdos655.PTS

/-! ### Finite union of closed intervals: pairwise disjoint decomposition with length subadditivity -/

/-- Two closed intervals `[a, b]` and `[c, d]` overlap iff `a ≤ d ∧ c ≤ b`. -/
def ivOverlap (I J : ℝ × ℝ) : Prop := I.1 ≤ J.2 ∧ J.1 ≤ I.2

lemma foldr_min_le_init (l : List ℝ) (a : ℝ) : l.foldr min a ≤ a := by
  induction l with
  | nil => simp
  | cons x t ih => exact le_trans (min_le_right _ _) ih

lemma foldr_min_le_mem (l : List ℝ) (a : ℝ) : ∀ x ∈ l, l.foldr min a ≤ x := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih x ht)

lemma foldr_min_eq_or_mem (l : List ℝ) (a : ℝ) : l.foldr min a = a ∨ l.foldr min a ∈ l := by
  induction l with
  | nil => left; rfl
  | cons y t ih =>
    rcases min_choice y (t.foldr min a) with h | h
    · right; rw [List.foldr_cons, h]; exact List.mem_cons_self
    · rw [List.foldr_cons, h]
      rcases ih with h' | h'
      · left; exact h'
      · right; exact List.mem_cons_of_mem _ h'

lemma le_foldr_max_init (l : List ℝ) (a : ℝ) : a ≤ l.foldr max a := by
  induction l with
  | nil => simp
  | cons x t ih => exact le_trans ih (le_max_right _ _)

lemma le_foldr_max_mem (l : List ℝ) (a : ℝ) : ∀ x ∈ l, x ≤ l.foldr max a := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih x ht) (le_max_right _ _)

lemma foldr_max_eq_or_mem (l : List ℝ) (a : ℝ) : l.foldr max a = a ∨ l.foldr max a ∈ l := by
  induction l with
  | nil => left; rfl
  | cons y t ih =>
    rcases max_choice y (t.foldr max a) with h | h
    · right; rw [List.foldr_cons, h]; exact List.mem_cons_self
    · rw [List.foldr_cons, h]
      rcases ih with h' | h'
      · left; exact h'
      · right; exact List.mem_cons_of_mem _ h'

lemma sum_map_filter_add_sum_map_filter_not {α : Type*} (D : List α) (p : α → Bool) (f : α → ℝ) :
    ((D.filter p).map f).sum + ((D.filter (fun J => !p J)).map f).sum = (D.map f).sum := by
  induction D with
  | nil => simp
  | cons K t ih =>
    by_cases hc : p K = true
    · simp only [List.filter_cons, hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      linarith
    · simp only [List.filter_cons, hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons, List.sum_cons]
      linarith

/-- Distinct members of a list that is pairwise disjoint as closed intervals are disjoint. -/
lemma pairwise_Icc_disjoint_of_mem {l : List (ℝ × ℝ)}
    (hl : l.Pairwise (fun A B => Disjoint (Set.Icc A.1 A.2) (Set.Icc B.1 B.2))) :
    ∀ A ∈ l, ∀ B ∈ l, A ≠ B → Disjoint (Set.Icc A.1 A.2) (Set.Icc B.1 B.2) := by
  induction l with
  | nil => intro A hA; simp at hA
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    intro A hA B hB hne
    rcases List.mem_cons.mp hA with rfl | hAt <;> rcases List.mem_cons.mp hB with rfl | hBt
    · exact absurd rfl hne
    · exact hl.1 B hBt
    · exact (hl.1 A hAt).symm
    · exact ih hl.2 A hAt B hBt hne

/-- A finite list-indexed union of measurable sets is measurable. -/
lemma measurableSet_biUnion_list {α β : Type*} [MeasurableSpace α] (l : List β) (f : β → Set α)
    (h : ∀ b ∈ l, MeasurableSet (f b)) : MeasurableSet (⋃ b ∈ l, f b) := by
  classical
  have heq : (⋃ b ∈ l, f b) = ⋃ b ∈ l.toFinset, f b := by ext x; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun b hb => h b (List.mem_toFinset.mp hb)

/-- A list of nonempty closed intervals that are pairwise disjoint has no duplicates. -/
lemma nodup_of_pairwise_Icc_disjoint {l : List (ℝ × ℝ)}
    (hl : l.Pairwise (fun A B => Disjoint (Set.Icc A.1 A.2) (Set.Icc B.1 B.2)))
    (hval : ∀ I ∈ l, I.1 ≤ I.2) : l.Nodup := by
  refine hl.imp_of_mem fun {A B} hA _ hdis hAB => ?_
  subst hAB
  exact Set.disjoint_left.mp hdis ⟨le_rfl, hval A hA⟩ ⟨le_rfl, hval A hA⟩

/-- Merge a list of valid closed intervals (`a ≤ b`) into pairwise disjoint closed intervals
with the same union and total length `≤` the sum of input lengths. -/
lemma exists_disjoint_interval_union (L : List (ℝ × ℝ)) (hvalid : ∀ I ∈ L, I.1 ≤ I.2) :
    ∃ D : List (ℝ × ℝ),
      (∀ I ∈ D, I.1 ≤ I.2) ∧
      D.Pairwise (fun I J => Disjoint (Set.Icc I.1 I.2) (Set.Icc J.1 J.2)) ∧
      (⋃ I ∈ D, Set.Icc I.1 I.2) = (⋃ I ∈ L, Set.Icc I.1 I.2) ∧
      (D.map fun I => I.2 - I.1).sum ≤ (L.map fun I => I.2 - I.1).sum := by
  classical
  induction L with
  | nil =>
    exact ⟨[], by simp, List.Pairwise.nil, by simp, by simp⟩
  | cons I₀ rest ih =>
    have hI₀ : I₀.1 ≤ I₀.2 := hvalid I₀ (by simp)
    have hrest : ∀ I ∈ rest, I.1 ≤ I.2 := fun I hI => hvalid I (by simp [hI])
    obtain ⟨D, hDval, hDpw, hDunion, hDlen⟩ := ih hrest
    let ov := D.filter (fun J => decide (ivOverlap I₀ J))
    let dis := D.filter (fun J => !decide (ivOverlap I₀ J))
    -- Note: every J ∈ dis is disjoint from I₀, and every J ∈ ov meets I₀
    have hov_mem : ∀ J ∈ ov, J ∈ D ∧ ivOverlap I₀ J := by
      intro J hJ
      have := List.mem_filter.mp hJ
      exact ⟨this.1, of_decide_eq_true this.2⟩
    have hdis_mem : ∀ J ∈ dis, J ∈ D ∧ ¬ ivOverlap I₀ J := by
      intro J hJ
      have := List.mem_filter.mp hJ
      exact ⟨this.1, by simpa using this.2⟩
    let lo : ℝ := (ov.map Prod.fst).foldr min I₀.1
    let hi : ℝ := (ov.map Prod.snd).foldr max I₀.2
    have hlo_le_I₀ : lo ≤ I₀.1 := foldr_min_le_init _ _
    have hI₀_le_hi : I₀.2 ≤ hi := le_foldr_max_init _ _
    have hlo_le_ov : ∀ J ∈ ov, lo ≤ J.1 := fun J hJ =>
      foldr_min_le_mem _ _ J.1 (List.mem_map_of_mem hJ)
    have hov_le_hi : ∀ J ∈ ov, J.2 ≤ hi := fun J hJ =>
      le_foldr_max_mem _ _ J.2 (List.mem_map_of_mem hJ)
    have hlo_att : lo = I₀.1 ∨ ∃ J ∈ ov, lo = J.1 := by
      rcases foldr_min_eq_or_mem (ov.map Prod.fst) I₀.1 with h | h
      · exact Or.inl h
      · obtain ⟨J, hJ, hJeq⟩ := List.mem_map.mp h
        exact Or.inr ⟨J, hJ, hJeq.symm⟩
    have hhi_att : hi = I₀.2 ∨ ∃ J ∈ ov, hi = J.2 := by
      rcases foldr_max_eq_or_mem (ov.map Prod.snd) I₀.2 with h | h
      · exact Or.inl h
      · obtain ⟨J, hJ, hJeq⟩ := List.mem_map.mp h
        exact Or.inr ⟨J, hJ, hJeq.symm⟩
    -- Note: if K ∈ dis and J ∈ ov, then K is disjoint from J AND from I₀, so K is disjoint from [lo, hi]!
    have hdis_disj_merged : ∀ K ∈ dis, Disjoint (Set.Icc lo hi) (Set.Icc K.1 K.2) := by
      intro K hK
      obtain ⟨hKD, hKno⟩ := hdis_mem K hK
      have hKval : K.1 ≤ K.2 := hDval K hKD
      have hnot_mem : ∀ x ∈ Set.Icc K.1 K.2, x ∉ Set.Icc lo hi := by
        intro x hxK ⟨hxlo, hxhi⟩
        -- Since ¬ ivOverlap I₀ K, either K.2 < I₀.1 or I₀.2 < K.1
        have hsep : K.2 < I₀.1 ∨ I₀.2 < K.1 := by
          unfold ivOverlap at hKno; push Not at hKno
          rcases lt_or_ge K.2 I₀.1 with h | h
          · exact Or.inl h
          · exact Or.inr (hKno h)
        rcases hsep with hlt | hgt
        · -- Then x ≤ K.2 < I₀.1, so lo < I₀.1, hence lo = J.1 for some J ∈ ov with J.1 ≤ x ≤ K.2 < I₀.1 ≤ J.2
          have hlo_lt : lo < I₀.1 := lt_of_le_of_lt (le_trans hxlo hxK.2) hlt
          rcases hlo_att with heq | ⟨J, hJov, hloJ⟩
          · linarith
          · obtain ⟨hJD, hJov'⟩ := hov_mem J hJov
            have hJK_ne : J ≠ K := fun h => hKno (h ▸ hJov')
            -- J and K are distinct elements of D, hence disjoint!
            have hJK_disj : Disjoint (Set.Icc J.1 J.2) (Set.Icc K.1 K.2) := 
              pairwise_Icc_disjoint_of_mem hDpw J hJD K hKD hJK_ne
            have hxJ : x ∈ Set.Icc J.1 J.2 := ⟨by linarith, by linarith [hJov'.1, hxK.2]⟩
            exact Set.disjoint_left.mp hJK_disj hxJ hxK
        · -- Symmetric: I₀.2 < K.1 ≤ x ≤ hi ⇒ hi = J.2 for some J ∈ ov with J.1 ≤ I₀.2 < K.1 ≤ x ≤ J.2
          have hhi_gt : I₀.2 < hi := lt_of_lt_of_le (lt_of_lt_of_le hgt hxK.1) hxhi
          rcases hhi_att with heq | ⟨J, hJov, hhiJ⟩
          · linarith
          · obtain ⟨hJD, hJov'⟩ := hov_mem J hJov
            have hJK_ne : J ≠ K := fun h => hKno (h ▸ hJov')
            have hJK_disj : Disjoint (Set.Icc J.1 J.2) (Set.Icc K.1 K.2) := 
              pairwise_Icc_disjoint_of_mem hDpw J hJD K hKD hJK_ne
            have hxJ : x ∈ Set.Icc J.1 J.2 := ⟨by linarith [hJov'.2, hxK.1], by linarith⟩
            exact Set.disjoint_left.mp hJK_disj hxJ hxK
      exact Set.disjoint_right.mpr hnot_mem
    -- Union of [lo, hi] equals I₀ ∪ ⋃_{J ∈ ov} J!
    have hmerged_union : Set.Icc lo hi = Set.Icc I₀.1 I₀.2 ∪ ⋃ J ∈ ov, Set.Icc J.1 J.2 := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ⟨hxlo, hxhi⟩
        by_cases h1 : x < I₀.1
        · rcases hlo_att with heq | ⟨J, hJov, hloJ⟩
          · linarith
          · right; refine ⟨J, hJov, by linarith, by linarith [(hov_mem J hJov).2.1]⟩
        · push Not at h1
          by_cases h2 : I₀.2 < x
          · rcases hhi_att with heq | ⟨J, hJov, hhiJ⟩
            · linarith
            · right; refine ⟨J, hJov, by linarith [(hov_mem J hJov).2.2], by linarith⟩
          · push Not at h2
            left; exact ⟨h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨J, hJov, h1, h2⟩)
        · exact ⟨le_trans hlo_le_I₀ h1, le_trans h2 hI₀_le_hi⟩
        · exact ⟨le_trans (hlo_le_ov J hJov) h1, le_trans h2 (hov_le_hi J hJov)⟩
    -- Length bound: hi - lo ≤ (I₀.2 - I₀.1) + (ov.map len).sum
    have hlen_merged : hi - lo ≤ (I₀.2 - I₀.1) + (ov.map fun J => J.2 - J.1).sum := by
      have hov_nn : ∀ J ∈ ov, 0 ≤ J.2 - J.1 := fun J hJ => sub_nonneg.mpr (hDval J (hov_mem J hJ).1)
      have hsum_ge_one : ∀ J ∈ ov, J.2 - J.1 ≤ (ov.map fun K => K.2 - K.1).sum := by
        intro J hJ
        exact List.single_le_sum (fun x hx => by
          obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hx; exact hov_nn K hK) _ (List.mem_map_of_mem hJ)
      have hsum_ge_two : ∀ J₁ ∈ ov, ∀ J₂ ∈ ov, J₁ ≠ J₂ →
          (J₁.2 - J₁.1) + (J₂.2 - J₂.1) ≤ (ov.map fun K => K.2 - K.1).sum := by
        -- Since D is pairwise disjoint (Wait: could D have duplicate empty? No, disjoint Icc implies distinct!)
        -- Wait: a valid Icc [a, b] with a ≤ b is nonempty, so Pairwise Disjoint implies Nodup!
        have hDnodup : D.Nodup := nodup_of_pairwise_Icc_disjoint hDpw hDval
        have hov_nodup : ov.Nodup := hDnodup.filter _
        intro J₁ hJ₁ J₂ hJ₂ hne
        have hle : ({J₁, J₂} : Finset (ℝ × ℝ)).sum (fun K => K.2 - K.1) ≤
            ov.toFinset.sum (fun K => K.2 - K.1) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
            rcases hK with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
          · intro K hK _; exact hov_nn K (List.mem_toFinset.mp hK)
        rw [Finset.sum_pair hne] at hle
        rw [List.sum_toFinset _ hov_nodup] at hle
        exact hle
      have hov_sum_nn : 0 ≤ (ov.map fun K => K.2 - K.1).sum :=
        List.sum_nonneg fun x hx => by obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hx; exact hov_nn K hK
      rcases hlo_att with hlo0 | ⟨J₁, hJ₁, hlo1⟩ <;> rcases hhi_att with hhi0 | ⟨J₂, hJ₂, hhi2⟩
      · linarith
      · have h1 := hsum_ge_one J₂ hJ₂
        obtain ⟨_, hov2b⟩ := (hov_mem J₂ hJ₂).2
        linarith
      · have h1 := hsum_ge_one J₁ hJ₁
        obtain ⟨hov1a, _⟩ := (hov_mem J₁ hJ₁).2
        linarith
      · by_cases heq : J₁ = J₂
        · subst heq
          have h1 := hsum_ge_one J₁ hJ₁
          linarith
        · have h2 := hsum_ge_two J₁ hJ₁ J₂ hJ₂ heq
          obtain ⟨hov1a, _⟩ := (hov_mem J₁ hJ₁).2
          obtain ⟨_, hov2b⟩ := (hov_mem J₂ hJ₂).2
          linarith
    -- Partition sum: (ov.map len).sum + (dis.map len).sum = (D.map len).sum
    have hsplit_sum : (ov.map fun J => J.2 - J.1).sum + (dis.map fun J => J.2 - J.1).sum =
        (D.map fun J => J.2 - J.1).sum :=
      sum_map_filter_add_sum_map_filter_not D (fun J => decide (ivOverlap I₀ J)) _
    refine ⟨(lo, hi) :: dis, ?_, ?_, ?_, ?_⟩
    · intro J hJ
      rcases List.mem_cons.mp hJ with rfl | hJd
      · exact le_trans hlo_le_I₀ (le_trans hI₀ hI₀_le_hi)
      · exact hDval J (hdis_mem J hJd).1
    · exact List.Pairwise.cons hdis_disj_merged (hDpw.filter _)
    · ext x
      simp only [List.mem_cons, Set.mem_iUnion]
      constructor
      · rintro ⟨J, rfl | hJd, hxJ⟩
        · rw [hmerged_union] at hxJ
          rcases hxJ with hxI₀ | hxov
          · exact ⟨I₀, Or.inl rfl, hxI₀⟩
          · obtain ⟨K, hKov, hxK⟩ := Set.mem_iUnion₂.mp hxov
            have hxD : x ∈ ⋃ A ∈ D, Set.Icc A.1 A.2 := Set.mem_iUnion₂.mpr ⟨K, (hov_mem K hKov).1, hxK⟩
            rw [hDunion] at hxD
            obtain ⟨A, hArest, hxA⟩ := Set.mem_iUnion₂.mp hxD
            exact ⟨A, Or.inr hArest, hxA⟩
        · have hxD : x ∈ ⋃ A ∈ D, Set.Icc A.1 A.2 := Set.mem_iUnion₂.mpr ⟨J, (hdis_mem J hJd).1, hxJ⟩
          rw [hDunion] at hxD
          obtain ⟨A, hArest, hxA⟩ := Set.mem_iUnion₂.mp hxD
          exact ⟨A, Or.inr hArest, hxA⟩
      · rintro ⟨J, rfl | hJrest, hxJ⟩
        · refine ⟨(lo, hi), Or.inl rfl, ?_⟩
          rw [hmerged_union]; exact Or.inl hxJ
        · have hxD : x ∈ ⋃ A ∈ D, Set.Icc A.1 A.2 := by
            rw [hDunion]; exact Set.mem_iUnion₂.mpr ⟨J, hJrest, hxJ⟩
          obtain ⟨K, hKD, hxK⟩ := Set.mem_iUnion₂.mp hxD
          by_cases hKov : ivOverlap I₀ K
          · refine ⟨(lo, hi), Or.inl rfl, ?_⟩
            rw [hmerged_union]
            exact Or.inr (Set.mem_iUnion₂.mpr ⟨K, List.mem_filter.mpr ⟨hKD, decide_eq_true hKov⟩, hxK⟩)
          · refine ⟨K, Or.inr (List.mem_filter.mpr ⟨hKD, by simp [hKov]⟩), hxK⟩
    · simp only [List.map_cons, List.sum_cons]
      linarith

/-- Helper: every nonempty relatively open subset of `M.S` has positive `M.μ`-measure. -/
lemma NormalizedMeasure.pos_of_sep (M : NormalizedMeasure) {A : Set ℝ²}
    (hA_ne : A.Nonempty) (hA_sub : A ⊆ M.S)
    {w : ℝ} (hw : 0 < w) (hsep : ∀ a ∈ A, ∀ z ∈ M.S \ A, w < dist a z) :
    0 < M.μ A := by
  obtain ⟨a, ha⟩ := hA_ne
  have hsub_ball : Metric.ball a w ∩ M.S ⊆ A := by
    intro z ⟨hzb, hzS⟩
    by_contra hzA
    have := hsep a ha z ⟨hzS, hzA⟩
    rw [Metric.mem_ball, dist_comm] at hzb
    linarith
  have hball_eq : M.μ (Metric.ball a w ∩ M.S) = M.μ (Metric.ball a w) := by
    apply measure_congr
    have hae : ∀ᵐ z ∂M.μ, z ∈ M.S := by rw [ae_iff]; exact M.hS_supp
    filter_upwards [hae] with z hz
    simp [hz]
  exact lt_of_lt_of_le (M.hS_min a (hA_sub ha) w hw) (by rw [← hball_eq]; exact measure_mono hsub_ball)

/-- Lemma 2.4 (directional width, Pham–Tran–Shen (5)):
for a finite `w`-separated partition `P` of `M.S` into pieces of diameter `≤ w`, `X ∈ PU ⊆ P`,
`U = ⋃ Y ∈ PU, Y`, with `w ≤ s`, `diam U ≤ s`, and `dist(U, S \ U) > 4s`:
`|inner ℝ (p - p') (c_X - c_U)| ≤ ((8 |P| + 1) ε / μ(X)) * s * w`. -/
lemma lem_PTS_2_4 (M : NormalizedMeasure) (P PU : Finset (Set ℝ²))
    (hPU_sub : PU ⊆ P) {X : Set ℝ²} (hX_PU : X ∈ PU)
    {w s : ℝ} (hw : 0 < w) (hws : w ≤ s)
    (hP_compact : ∀ Y ∈ P, IsCompact Y)
    (hP_ne : ∀ Y ∈ P, Y.Nonempty)
    (hP_cover : (⋃ Y ∈ P, Y) = M.S)
    (hP_diam : ∀ Y ∈ P, Metric.diam Y ≤ w)
    (hP_sep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, w < dist a b)
    (hU_diam : Metric.diam (⋃ Y ∈ PU, Y) ≤ s)
    (hU_sep : ∀ u ∈ (⋃ Y ∈ PU, Y), ∀ z ∈ M.S \ (⋃ Y ∈ PU, Y), 4 * s < dist u z)
    {p p' : ℝ²} (hp : p ∈ X) (hp' : p' ∈ X) :
    |inner ℝ (p - p') (barycenter M.μ X - barycenter M.μ (⋃ Y ∈ PU, Y))| ≤
      ((8 * (P.card : ℝ) + 1) * diskDiscrep M.μ M.S / (M.μ X).toReal) * s * w := by
  classical
  haveI := M.hprob
  set U : Set ℝ² := ⋃ Y ∈ PU, Y
  set ε := diskDiscrep M.μ M.S
  have hε_nn : 0 ≤ ε := diskDiscrep_nonneg M.μ M.hS_ne
  have hs_pos : 0 < s := lt_of_lt_of_le hw hws
  have hP_sub_S : ∀ Y ∈ P, Y ⊆ M.S := fun Y hY z hz => by
    rw [← hP_cover]; exact Set.mem_iUnion₂.mpr ⟨Y, hY, hz⟩
  have hU_sub_S : U ⊆ M.S := fun z hz => by
    obtain ⟨Y, hY, hzY⟩ := Set.mem_iUnion₂.mp hz; exact hP_sub_S Y (hPU_sub hY) hzY
  have hX_P : X ∈ P := hPU_sub hX_PU
  have hpS : p ∈ M.S := hP_sub_S X hX_P hp
  have hp'S : p' ∈ M.S := hP_sub_S X hX_P hp'
  -- Every Y ∈ P is compact (hence measurable), nonempty, and separated by > w from S \ Y, so μ Y > 0
  have hY_meas : ∀ Y ∈ P, MeasurableSet Y := fun Y hY => (hP_compact Y hY).isClosed.measurableSet
  have hY_pos : ∀ Y ∈ P, 0 < M.μ Y := by
    intro Y hY
    refine M.pos_of_sep (hP_ne Y hY) (hP_sub_S Y hY) hw fun a ha z ⟨hzS, hzY⟩ => ?_
    rw [← hP_cover] at hzS
    obtain ⟨Z, hZP, hzZ⟩ := Set.mem_iUnion₂.mp hzS
    have hYZ : Y ≠ Z := fun h => hzY (h ▸ hzZ)
    exact hP_sep Y hY Z hZP hYZ a ha z hzZ
  have hX_pos : 0 < (M.μ X).toReal := ENNReal.toReal_pos (ne_of_gt (hY_pos X hX_P)) (measure_ne_top M.μ X)
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion PU fun Y hY => hY_meas Y (hPU_sub hY)
  have hX_sub_U : X ⊆ U := fun z hz => Set.mem_iUnion₂.mpr ⟨X, hX_PU, hz⟩
  have hμX_le_μU : (M.μ X).toReal ≤ (M.μ U).toReal :=
    ENNReal.toReal_mono (measure_ne_top M.μ U) (measure_mono hX_sub_U)
  have hU_pos : 0 < (M.μ U).toReal := lt_of_lt_of_le hX_pos hμX_le_μU
  -- For every Y ∈ PU, barycenter c_Y lies in convex hull / satisfies dist(z, c_Y) ≤ diam Y ≤ w and dist(c_X, c_Y) ≤ s!
  have hbary_dist : ∀ {A : Set ℝ²}, MeasurableSet A → A ⊆ M.S → 0 < M.μ A →
      ∀ x : ℝ², (∀ z ∈ A, dist x z ≤ s) → dist x (barycenter M.μ A) ≤ s := by
    intro A hA_m hA_sub hA_p x hx
    have hA_pos : 0 < (M.μ A).toReal := ENNReal.toReal_pos (ne_of_gt hA_p) (measure_ne_top M.μ A)
    have hdiff : x - barycenter M.μ A = ((M.μ A).toReal)⁻¹ • ∫ z in A, (x - z) ∂M.μ := by
      rw [integral_sub (integrableOn_const (measure_lt_top M.μ A).ne) M.integrable_id.integrableOn,
        setIntegral_const, Measure.real, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hA_pos), one_smul]
      rfl
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hA_pos))]
    calc ((M.μ A).toReal)⁻¹ * ‖∫ z in A, (x - z) ∂M.μ‖
        ≤ ((M.μ A).toReal)⁻¹ * ∫ z in A, ‖x - z‖ ∂M.μ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr (le_of_lt hA_pos))
      _ ≤ ((M.μ A).toReal)⁻¹ * ∫ _z in A, s ∂M.μ := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hA_pos))
          apply setIntegral_mono_on
          · exact ((integrableOn_const (measure_lt_top M.μ A).ne).sub M.integrable_id.integrableOn).norm
          · exact integrableOn_const (measure_lt_top M.μ A).ne
          · exact hA_m
          · intro z hz; rw [← dist_eq_norm]; exact hx z hz
      _ = s := by
          rw [setIntegral_const, Measure.real, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hA_pos), one_mul]
  -- Same bound with radius w for pieces Y ∈ P
  have hbary_dist_w : ∀ Y ∈ P, ∀ x ∈ Y, dist x (barycenter M.μ Y) ≤ w := by
    intro Y hY x hx
    have hY_p := hY_pos Y hY
    have hY_pos' : 0 < (M.μ Y).toReal := ENNReal.toReal_pos (ne_of_gt hY_p) (measure_ne_top M.μ Y)
    have hdiff : x - barycenter M.μ Y = ((M.μ Y).toReal)⁻¹ • ∫ z in Y, (x - z) ∂M.μ := by
      rw [integral_sub (integrableOn_const (measure_lt_top M.μ Y).ne) M.integrable_id.integrableOn,
        setIntegral_const, Measure.real, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hY_pos'), one_smul]
      rfl
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hY_pos'))]
    calc ((M.μ Y).toReal)⁻¹ * ‖∫ z in Y, (x - z) ∂M.μ‖
        ≤ ((M.μ Y).toReal)⁻¹ * ∫ z in Y, ‖x - z‖ ∂M.μ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr (le_of_lt hY_pos'))
      _ ≤ ((M.μ Y).toReal)⁻¹ * ∫ _z in Y, w ∂M.μ := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hY_pos'))
          apply setIntegral_mono_on
          · exact ((integrableOn_const (measure_lt_top M.μ Y).ne).sub M.integrable_id.integrableOn).norm
          · exact integrableOn_const (measure_lt_top M.μ Y).ne
          · exact hY_meas Y hY
          · intro z hz
            rw [← dist_eq_norm]
            exact le_trans (Metric.dist_le_diam_of_mem (hP_compact Y hY).isBounded hx hz) (hP_diam Y hY)
      _ = w := by
          rw [setIntegral_const, Measure.real, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hY_pos'), one_mul]
  have hU_bdd : Bornology.IsBounded U := (PU.isCompact_biUnion fun Y hY => hP_compact Y (hPU_sub hY)).isBounded
  have hcXcY_le_s : ∀ Y ∈ PU, dist (barycenter M.μ X) (barycenter M.μ Y) ≤ s := by
    intro Y hY
    refine hbary_dist (hY_meas Y (hPU_sub hY)) (hP_sub_S Y (hPU_sub hY)) (hY_pos Y (hPU_sub hY)) _ fun z hz => ?_
    rw [dist_comm]
    refine hbary_dist (hY_meas X hX_P) (hP_sub_S X hX_P) (hY_pos X hX_P) z fun x hx => ?_
    exact le_trans (Metric.dist_le_diam_of_mem hU_bdd (Set.mem_iUnion₂.mpr ⟨Y, hY, hz⟩) (hX_sub_U hx)) hU_diam
  -- For each Y ∈ PU, define J_Y = [max 0 (‖c_X - c_Y‖² - 4sw), ‖c_X - c_Y‖² + 4sw]
  let J_Y : Set ℝ² → ℝ × ℝ := fun Y =>
    (max 0 (dist (barycenter M.μ X) (barycenter M.μ Y) ^ 2 - 4 * s * w),
     dist (barycenter M.μ X) (barycenter M.μ Y) ^ 2 + 4 * s * w)
  have hJY_val : ∀ Y ∈ PU, (J_Y Y).1 ≤ (J_Y Y).2 := fun Y _ =>
    max_le (by positivity) (by nlinarith)
  have hJY_contains : ∀ Y ∈ PU, ∀ x ∈ X, ∀ z ∈ Y, ‖x - z‖ ^ 2 ∈ Set.Icc (J_Y Y).1 (J_Y Y).2 := by
    intro Y hY x hx z hz
    have hd_xz : dist x z ≤ s :=
      le_trans (Metric.dist_le_diam_of_mem hU_bdd (hX_sub_U hx) (Set.mem_iUnion₂.mpr ⟨Y, hY, hz⟩)) hU_diam
    have hd_cc : dist (barycenter M.μ X) (barycenter M.μ Y) ≤ s := hcXcY_le_s Y hY
    have hd_diff : |dist x z - dist (barycenter M.μ X) (barycenter M.μ Y)| ≤ 2 * w := by
      have h1 := hbary_dist_w X hX_P x hx
      have h2 := hbary_dist_w Y (hPU_sub hY) z hz
      rw [abs_le]
      have ht1 : dist x z ≤ dist x (barycenter M.μ X) + dist (barycenter M.μ X) (barycenter M.μ Y) + dist (barycenter M.μ Y) z := by
        linarith [dist_triangle x (barycenter M.μ X) z,
          dist_triangle (barycenter M.μ X) (barycenter M.μ Y) z]
      have ht2 : dist (barycenter M.μ X) (barycenter M.μ Y) ≤
          dist (barycenter M.μ X) x + dist x z + dist z (barycenter M.μ Y) := by
        linarith [dist_triangle (barycenter M.μ X) x (barycenter M.μ Y),
          dist_triangle x z (barycenter M.μ Y)]
      rw [dist_comm (barycenter M.μ Y) z] at ht1
      rw [dist_comm (barycenter M.μ X) x] at ht2
      constructor <;> linarith
    have hsq_diff : |dist x z ^ 2 - dist (barycenter M.μ X) (barycenter M.μ Y) ^ 2| ≤ 4 * s * w := by
      have hfac : dist x z ^ 2 - dist (barycenter M.μ X) (barycenter M.μ Y) ^ 2 =
          (dist x z - dist (barycenter M.μ X) (barycenter M.μ Y)) *
          (dist x z + dist (barycenter M.μ X) (barycenter M.μ Y)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      nlinarith [abs_nonneg (dist x z - dist (barycenter M.μ X) (barycenter M.μ Y))]
    rw [← dist_eq_norm]
    rw [abs_le] at hsq_diff
    exact ⟨max_le (sq_nonneg _) (by linarith), by linarith⟩
  -- Merge the list `PU.toList.map J_Y` into pairwise disjoint closed intervals `D`
  let L_iv : List (ℝ × ℝ) := PU.toList.map J_Y
  have hL_valid : ∀ I ∈ L_iv, I.1 ≤ I.2 := by
    intro I hI; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hI
    exact hJY_val Y (Finset.mem_toList.mp hY)
  obtain ⟨D, hDval, hDpw, hDunion, hDlen⟩ := exists_disjoint_interval_union L_iv hL_valid
  -- Every I ∈ D has 0 ≤ I.1 and I.2 ≤ 5 s² (since every J_Y has 0 ≤ J_Y.1 and J_Y.2 ≤ s² + 4sw ≤ 5s²)
  have hD_bounds : ∀ I ∈ D, 0 ≤ I.1 ∧ I.2 ≤ 5 * s ^ 2 := by
    intro I hI
    have hI_nonempty : I.1 ∈ ⋃ J ∈ D, Set.Icc J.1 J.2 := Set.mem_iUnion₂.mpr ⟨I, hI, le_rfl, hDval I hI⟩
    have hI2_mem : I.2 ∈ ⋃ J ∈ D, Set.Icc J.1 J.2 := Set.mem_iUnion₂.mpr ⟨I, hI, hDval I hI, le_rfl⟩
    rw [hDunion] at hI_nonempty hI2_mem
    obtain ⟨J₁, hJ₁, h1, _⟩ := Set.mem_iUnion₂.mp hI_nonempty
    obtain ⟨Y₁, _, rfl⟩ := List.mem_map.mp hJ₁
    obtain ⟨J₂, hJ₂, _, h2⟩ := Set.mem_iUnion₂.mp hI2_mem
    obtain ⟨Y₂, hY₂, rfl⟩ := List.mem_map.mp hJ₂
    have hd2 : dist (barycenter M.μ X) (barycenter M.μ Y₂) ≤ s := hcXcY_le_s Y₂ (Finset.mem_toList.mp hY₂)
    refine ⟨le_trans (le_max_left 0 _) h1, ?_⟩
    have hsq2 : dist (barycenter M.μ X) (barycenter M.μ Y₂) ^ 2 ≤ s ^ 2 := by nlinarith [dist_nonneg (x := barycenter M.μ X) (y := barycenter M.μ Y₂)]
    nlinarith
  -- For each I ∈ D, let T_I := {z ∈ U | ∃ Y ∈ PU, z ∈ Y ∧ (J_Y Y).1 ∈ Icc I.1 I.2}
  -- Better: T_I := {z ∈ M.S | ‖p - z‖² ∈ Icc I.1 I.2}! We check that for EVERY x ∈ X, {z ∈ M.S | ‖x - z‖² ∈ I} = T_I!
  have hsel_indep : ∀ I ∈ D, ∀ x ∈ X,
      {z ∈ M.S | ‖x - z‖ ^ 2 ∈ Set.Icc I.1 I.2} =
      ⋃ Y ∈ PU.filter (fun Y => Set.Icc (J_Y Y).1 (J_Y Y).2 ⊆ Set.Icc I.1 I.2), Y := by
    intro I hI x hx
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hzS, hzxI⟩
      -- First z ∈ U (since z ∈ M.S \ U ⇒ dist x z > 4s ⇒ ‖x - z‖² > 16s² > 5s² ≥ I.2)
      have hzU : z ∈ U := by
        by_contra hzU
        have hgt := hU_sep x (hX_sub_U hx) z ⟨hzS, hzU⟩
        rw [dist_eq_norm] at hgt
        have hsq : 16 * s ^ 2 < ‖x - z‖ ^ 2 := by nlinarith
        linarith [(hD_bounds I hI).2, hzxI.2, sq_nonneg s]
      obtain ⟨Y, hY, hzY⟩ := Set.mem_iUnion₂.mp hzU
      refine ⟨Y, ⟨hY, ?_⟩, hzY⟩
      -- Since ‖x - z‖² ∈ Icc (J_Y Y) ∩ Icc I, and Icc (J_Y Y) ⊆ ⋃ D (pairwise disjoint closed intervals),
      -- by connectedness of Icc (J_Y Y), Icc (J_Y Y) ⊆ Icc I!
      have hmeet := hJY_contains Y hY x hx z hzY
      intro t ht
      have htU : t ∈ ⋃ K ∈ D, Set.Icc K.1 K.2 := by
        rw [hDunion]; exact Set.mem_iUnion₂.mpr ⟨J_Y Y, List.mem_map_of_mem (Finset.mem_toList.mpr hY), ht⟩
      -- Connectedness of closed interval J_Y Y: it cannot split between I and D \ {I}
      -- Even simpler directly on ℝ: suppose t ∉ Icc I, say t > I.2 (other side symmetric).
      -- Let s₀ = ‖x - z‖² ∈ Icc I ∩ Icc (J_Y Y). Then [s₀, t] ⊆ Icc (J_Y Y) ⊆ ⋃ D, so I.2 + δ ∈ ⋃_{K ∈ D, K ≠ I} K for all small δ > 0!
      -- Since D is finite and each K ≠ I is closed and disjoint from I, dist(I.2, ⋃_{K ≠ I} K) > 0, contradiction!
      by_contra htI
      have hs0I : ‖x - z‖ ^ 2 ∈ Set.Icc I.1 I.2 := hzxI
      have hK_closed : IsClosed (⋃ K ∈ D.filter (· ≠ I), Set.Icc K.1 K.2) :=
        (D.filter (· ≠ I)).finite_toSet.isClosed_biUnion fun K _ => isClosed_Icc
      have hdisj_all : Disjoint (Set.Icc I.1 I.2) (⋃ K ∈ D.filter (· ≠ I), Set.Icc K.1 K.2) := by
        rw [Set.disjoint_iUnion₂_right]
        intro K hK
        have hKD : K ∈ D := (List.mem_filter.mp hK).1
        have hKne : K ≠ I := of_decide_eq_true (List.mem_filter.mp hK).2
        exact pairwise_Icc_disjoint_of_mem hDpw I hI K hKD hKne.symm
      have hcov_JY : Set.Icc (J_Y Y).1 (J_Y Y).2 ⊆
          Set.Icc I.1 I.2 ∪ (⋃ K ∈ D.filter (· ≠ I), Set.Icc K.1 K.2) := by
        intro r hr
        have hrD : r ∈ ⋃ K ∈ D, Set.Icc K.1 K.2 := by
          rw [hDunion]; exact Set.mem_iUnion₂.mpr ⟨J_Y Y, List.mem_map_of_mem (Finset.mem_toList.mpr hY), hr⟩
        obtain ⟨K, hKD, hrK⟩ := Set.mem_iUnion₂.mp hrD
        by_cases hKI : K = I
        · exact Or.inl (hKI ▸ hrK)
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨K, List.mem_filter.mpr ⟨hKD, decide_eq_true hKI⟩, hrK⟩)
      have hconn : IsConnected (Set.Icc (J_Y Y).1 (J_Y Y).2) := isConnected_Icc (hJY_val Y hY)
      have hne1 : (Set.Icc (J_Y Y).1 (J_Y Y).2 ∩ Set.Icc I.1 I.2).Nonempty := ⟨‖x - z‖ ^ 2, hmeet, hs0I⟩
      have hne2 : (Set.Icc (J_Y Y).1 (J_Y Y).2 ∩ (⋃ K ∈ D.filter (· ≠ I), Set.Icc K.1 K.2)).Nonempty := by
        rcases hcov_JY ht with h1 | h2
        · exact (htI h1).elim
        · exact ⟨t, ht, h2⟩
      have hmeet_closed := isPreconnected_closed_iff.mp hconn.isPreconnected _ _ isClosed_Icc hK_closed
        hcov_JY hne1 hne2
      obtain ⟨r, _, hr1, hr2⟩ := hmeet_closed
      exact Set.disjoint_left.mp hdisj_all hr1 hr2
    · rintro ⟨Y, ⟨hY, hJY_sub⟩, hzY⟩
      exact ⟨hP_sub_S Y (hPU_sub hY) hzY, hJY_sub (hJY_contains Y hY x hx z hzY)⟩
  -- Sum the second-moment differences over D!
  -- Each Y ∈ PU lies in a UNIQUE I ∈ D (since J_Y Y is nonempty and D is pairwise disjoint!)
  -- Therefore ∫_U (‖p - z‖² - ‖p' - z‖²) dμ = ∑_{I ∈ D} ∫_{T_I} (‖p - z‖² - ‖p' - z‖²) dμ!
  have hsum_U : (M.μ U).toReal * |‖p - barycenter M.μ U‖ ^ 2 - ‖p' - barycenter M.μ U‖ ^ 2| ≤
      16 * (P.card : ℝ) * ε * s * w := by
    let T_of : ℝ × ℝ → Set ℝ² := fun I =>
      ⋃ Y ∈ PU.filter (fun Y => Set.Icc (J_Y Y).1 (J_Y Y).2 ⊆ Set.Icc I.1 I.2), Y
    have hT_meas : ∀ I ∈ D, MeasurableSet (T_of I) := fun I _ =>
      Finset.measurableSet_biUnion _ fun Y hY => hY_meas Y (hPU_sub (Finset.mem_filter.mp hY).1)
    have hT_sub : ∀ I ∈ D, T_of I ⊆ M.S := fun I _ z hz => by
      obtain ⟨Y, hY, hzY⟩ := Set.mem_iUnion₂.mp hz
      exact hP_sub_S Y (hPU_sub (Finset.mem_filter.mp hY).1) hzY
    have hT_eq : ∀ I ∈ D, T_of I = {z ∈ M.S | ‖p - z‖ ^ 2 ∈ Set.Icc I.1 I.2} :=
      fun I hI => (hsel_indep I hI p hp).symm
    have hT_pw : D.Pairwise (fun I J => Disjoint (T_of I) (T_of J)) := by
      refine hDpw.imp_of_mem fun {I J} hI hJ hdisj => ?_
      rw [Set.disjoint_left]
      intro z hzI hzJ
      rw [hT_eq I hI] at hzI
      rw [hT_eq J hJ] at hzJ
      exact Set.disjoint_left.mp hdisj hzI.2 hzJ.2
    have hT_union : (⋃ I ∈ D, T_of I) = U := by
      ext z
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨I, _, hzT⟩
        obtain ⟨Y, hY, hzY⟩ := Set.mem_iUnion₂.mp hzT
        exact Set.mem_iUnion₂.mpr ⟨Y, (Finset.mem_filter.mp hY).1, hzY⟩
      · intro hzU
        obtain ⟨Y, hY, hzY⟩ := Set.mem_iUnion₂.mp hzU
        have hmem := hJY_contains Y hY p hp z hzY
        have hmemD : ‖p - z‖ ^ 2 ∈ ⋃ I ∈ D, Set.Icc I.1 I.2 := by
          rw [hDunion]; exact Set.mem_iUnion₂.mpr ⟨J_Y Y, List.mem_map_of_mem (Finset.mem_toList.mpr hY), hmem⟩
        obtain ⟨I, hI, hI_mem⟩ := Set.mem_iUnion₂.mp hmemD
        refine ⟨I, hI, ?_⟩
        rw [hT_eq I hI]
        exact ⟨hP_sub_S Y (hPU_sub hY) hzY, hI_mem⟩
    -- Parallel-axis identity on U: (μ U).toReal * (‖p - cU‖² - ‖p' - cU‖²) = ∫_U (‖p - z‖² - ‖p' - z‖²) dμ
    have hpar_set : ∀ {A : Set ℝ²}, MeasurableSet A → 0 < M.μ A →
        (M.μ A).toReal * (‖p - barycenter M.μ A‖ ^ 2 - ‖p' - barycenter M.μ A‖ ^ 2) =
        ∫ z in A, (‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) ∂M.μ := by
      intro A hAm hAp
      have hA_pos : 0 < (M.μ A).toReal := ENNReal.toReal_pos (ne_of_gt hAp) (measure_ne_top M.μ A)
      have hbary0 : ∫ z in A, (z - barycenter M.μ A) ∂M.μ = 0 := by
        rw [integral_sub M.integrable_id.integrableOn (integrableOn_const (measure_lt_top M.μ A).ne),
          setIntegral_const, Measure.real]
        simp only [barycenter]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hA_pos), one_smul, sub_self]
      have hid : ∀ z : ℝ², ‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2 =
          (‖p - barycenter M.μ A‖ ^ 2 - ‖p' - barycenter M.μ A‖ ^ 2) -
          2 * inner ℝ (p - p') (z - barycenter M.μ A) := by
        intro z
        have h1 : ‖p - z‖ ^ 2 = ‖p - barycenter M.μ A‖ ^ 2 - 2 * inner ℝ (p - barycenter M.μ A) (z - barycenter M.μ A) + ‖z - barycenter M.μ A‖ ^ 2 := by
          have : p - z = (p - barycenter M.μ A) - (z - barycenter M.μ A) := by abel
          rw [this, norm_sub_sq_real]
        have h2 : ‖p' - z‖ ^ 2 = ‖p' - barycenter M.μ A‖ ^ 2 - 2 * inner ℝ (p' - barycenter M.μ A) (z - barycenter M.μ A) + ‖z - barycenter M.μ A‖ ^ 2 := by
          have : p' - z = (p' - barycenter M.μ A) - (z - barycenter M.μ A) := by abel
          rw [this, norm_sub_sq_real]
        have h3 : inner ℝ (p - barycenter M.μ A) (z - barycenter M.μ A) -
            inner ℝ (p' - barycenter M.μ A) (z - barycenter M.μ A) =
            inner ℝ (p - p') (z - barycenter M.μ A) := by
          rw [← inner_sub_left]; congr 1; abel
        linarith
      rw [show (fun z : ℝ² => ‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) = fun z =>
          (‖p - barycenter M.μ A‖ ^ 2 - ‖p' - barycenter M.μ A‖ ^ 2) -
          2 * inner ℝ (p - p') (z - barycenter M.μ A) from funext hid]
      have hint_zc : IntegrableOn (fun z : ℝ² => z - barycenter M.μ A) A M.μ :=
        M.integrable_id.integrableOn.sub (integrableOn_const (measure_lt_top M.μ A).ne)
      have hint_in : IntegrableOn (fun z : ℝ² => inner ℝ (p - p') (z - barycenter M.μ A)) A M.μ :=
        (innerSL ℝ (p - p')).integrable_comp hint_zc
      have hint_in0 : ∫ z in A, inner ℝ (p - p') (z - barycenter M.μ A) ∂M.μ = 0 := by
        rw [show (fun z : ℝ² => inner ℝ (p - p') (z - barycenter M.μ A)) =
            fun z => (innerSL ℝ (p - p')) (z - barycenter M.μ A) from rfl,
          ContinuousLinearMap.integral_comp_comm _ hint_zc, hbary0, map_zero]
      rw [integral_sub (integrableOn_const (measure_lt_top M.μ A).ne) (hint_in.const_mul 2),
        setIntegral_const, Measure.real, smul_eq_mul, integral_const_mul, hint_in0, mul_zero, sub_zero]
    -- Integrability of ‖p - z‖² - ‖p' - z‖²
    have hint_diff : Integrable (fun z : ℝ² => ‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) M.μ := by
      have h1 : ∀ z : ℝ², ‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2 = (‖p‖ ^ 2 - ‖p'‖ ^ 2) - 2 * inner ℝ (p - p') z := by
        intro z
        rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]; ring
      simp_rw [h1]
      exact (integrable_const _).sub (((innerSL ℝ (p - p')).integrable_comp M.integrable_id).const_mul 2)
    -- Integral over U = sum over I ∈ D of integral over T_of I
    have hint_split : ∫ z in U, (‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) ∂M.μ =
        (D.map fun I => ∫ z in T_of I, (‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) ∂M.μ).sum := by
      rw [← hT_union]
      have hlist : ∀ (l : List (ℝ × ℝ)),
          (∀ I ∈ l, MeasurableSet (T_of I)) →
          l.Pairwise (fun I J => Disjoint (T_of I) (T_of J)) →
          ∫ z in (⋃ I ∈ l, T_of I), (‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) ∂M.μ =
            (l.map fun I => ∫ z in T_of I, (‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) ∂M.μ).sum := by
        intro l hl_m hl_pw
        induction l with
        | nil => simp
        | cons I rest ih =>
          simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, List.map_cons, List.sum_cons]
          have hI_m := hl_m I (by simp)
          have hrest_m : MeasurableSet (⋃ J ∈ rest, T_of J) :=
            measurableSet_biUnion_list rest T_of fun J hJ => hl_m J (by simp [hJ])
          have hdisj : Disjoint (T_of I) (⋃ J ∈ rest, T_of J) := by
            rw [Set.disjoint_iUnion₂_right]
            exact fun J hJ => (List.pairwise_cons.mp hl_pw).1 J hJ
          rw [setIntegral_union hdisj hrest_m hint_diff.integrableOn hint_diff.integrableOn,
            ih (fun J hJ => hl_m J (by simp [hJ])) (List.pairwise_cons.mp hl_pw).2]
      exact hlist D hT_meas hT_pw
    -- Bound each term in D by 2 * ε * (I.2 - I.1) via lem_PTS_2_3_moment
    have hterm_le : ∀ I ∈ D,
        |∫ z in T_of I, (‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) ∂M.μ| ≤ 2 * ε * (I.2 - I.1) := by
      intro I hI
      by_cases hTI0 : M.μ (T_of I) = 0
      · rw [Measure.restrict_eq_zero.mpr hTI0, integral_zero_measure, abs_zero]
        have := hDval I hI; positivity
      · have hTI_pos : 0 < M.μ (T_of I) := pos_iff_ne_zero.mpr hTI0
        rw [← hpar_set (hT_meas I hI) hTI_pos, abs_mul,
          abs_of_pos (ENNReal.toReal_pos hTI0 (measure_ne_top M.μ _))]
        exact lem_PTS_2_3_moment M (hT_meas I hI) (hT_sub I hI) hTI_pos (hD_bounds I hI).1 (hDval I hI)
          hpS hp'S (hsel_indep I hI p hp) (hsel_indep I hI p' hp')
    -- Bound total length of D by 8 |P| s w
    have hL_len : (L_iv.map fun I => I.2 - I.1).sum ≤ 8 * (P.card : ℝ) * s * w := by
      have h1 : (L_iv.map fun I => I.2 - I.1).sum = ∑ Y ∈ PU, ((J_Y Y).2 - (J_Y Y).1) := by
        simp only [L_iv, List.map_map]
        rw [Finset.sum_map_toList]
        rfl
      rw [h1]
      calc ∑ Y ∈ PU, ((J_Y Y).2 - (J_Y Y).1)
          ≤ ∑ _Y ∈ PU, (8 * s * w) := by
            apply Finset.sum_le_sum; intro Y _
            have hge : dist (barycenter M.μ X) (barycenter M.μ Y) ^ 2 - 4 * s * w ≤ (J_Y Y).1 :=
              le_max_right _ _
            dsimp only [J_Y]; linarith
        _ = (PU.card : ℝ) * (8 * s * w) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P.card : ℝ) * (8 * s * w) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPU_sub) (by positivity)
        _ = 8 * (P.card : ℝ) * s * w := by ring
    have hU_mpos : 0 < M.μ U := lt_of_lt_of_le (hY_pos X hX_P) (measure_mono hX_sub_U)
    have hmul_abs : (M.μ U).toReal * |‖p - barycenter M.μ U‖ ^ 2 - ‖p' - barycenter M.μ U‖ ^ 2| =
        |(M.μ U).toReal * (‖p - barycenter M.μ U‖ ^ 2 - ‖p' - barycenter M.μ U‖ ^ 2)| := by
      rw [abs_mul, abs_of_pos hU_pos]
    rw [hmul_abs, hpar_set hU_meas hU_mpos, hint_split]
    have hlist_tri : ∀ (l : List (ℝ × ℝ)), (∀ I ∈ l, |∫ z in T_of I, (‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) ∂M.μ| ≤ 2 * ε * (I.2 - I.1)) →
        |(l.map fun I => ∫ z in T_of I, (‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) ∂M.μ).sum| ≤
        2 * ε * (l.map fun I => I.2 - I.1).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons I t ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hl I (by simp)
        have h2 := ih (fun K hK => hl K (by simp [hK]))
        calc |∫ z in T_of I, (‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) ∂M.μ + _|
            ≤ |∫ z in T_of I, (‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) ∂M.μ| + |_| := abs_add_le _ _
          _ ≤ 2 * ε * (I.2 - I.1) + 2 * ε * (t.map fun K => K.2 - K.1).sum := add_le_add h1 h2
          _ = 2 * ε * ((I.2 - I.1) + (t.map fun K => K.2 - K.1).sum) := by ring
    calc |(D.map fun I => ∫ z in T_of I, (‖p - z‖ ^ 2 - ‖p' - z‖ ^ 2) ∂M.μ).sum|
        ≤ 2 * ε * (D.map fun I => I.2 - I.1).sum := hlist_tri D hterm_le
      _ ≤ 2 * ε * (L_iv.map fun I => I.2 - I.1).sum := mul_le_mul_of_nonneg_left hDlen (by positivity)
      _ ≤ 2 * ε * (8 * (P.card : ℝ) * s * w) := mul_le_mul_of_nonneg_left hL_len (by positivity)
      _ = 16 * (P.card : ℝ) * ε * s * w := by ring
  -- Second application of Lemma 2.3 on [0, w²] selecting X
  have hsel_X : ∀ x ∈ X, {z ∈ M.S | ‖x - z‖ ^ 2 ∈ Set.Icc (0 : ℝ) (w ^ 2)} = X := by
    intro x hx; ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, sq_nonneg, true_and]
    constructor
    · rintro ⟨hzS, hle⟩
      by_contra hzX
      rw [← hP_cover] at hzS
      obtain ⟨Z, hZP, hzZ⟩ := Set.mem_iUnion₂.mp hzS
      have hXZ : X ≠ Z := fun h => hzX (h ▸ hzZ)
      have hgt := hP_sep X hX_P Z hZP hXZ x hx z hzZ
      rw [dist_eq_norm] at hgt
      nlinarith
    · intro hzX
      refine ⟨hP_sub_S X hX_P hzX, ?_⟩
      have hle : dist x z ≤ w := le_trans (Metric.dist_le_diam_of_mem (hP_compact X hX_P).isBounded hx hzX) (hP_diam X hX_P)
      rw [dist_eq_norm] at hle
      nlinarith [norm_nonneg (x - z)]
  have hsum_X : (M.μ X).toReal * |‖p - barycenter M.μ X‖ ^ 2 - ‖p' - barycenter M.μ X‖ ^ 2| ≤
      2 * ε * w ^ 2 := by
    have := lem_PTS_2_3_moment M (hY_meas X hX_P) (hP_sub_S X hX_P) (hY_pos X hX_P)
      le_rfl (sq_nonneg w) hpS hp'S (hsel_X p hp) (hsel_X p' hp')
    simpa only [sub_zero] using this
  -- Combine via 2 ⟨p - p', c_X - c_U⟩ = (‖p - c_U‖² - ‖p' - c_U‖²) - (‖p - c_X‖² - ‖p' - c_X‖²)
  have hid2 : 2 * inner ℝ (p - p') (barycenter M.μ X - barycenter M.μ U) =
      (‖p - barycenter M.μ U‖ ^ 2 - ‖p' - barycenter M.μ U‖ ^ 2) -
      (‖p - barycenter M.μ X‖ ^ 2 - ‖p' - barycenter M.μ X‖ ^ 2) := by
    rw [norm_sub_sq_real p (barycenter M.μ U), norm_sub_sq_real p' (barycenter M.μ U),
      norm_sub_sq_real p (barycenter M.μ X), norm_sub_sq_real p' (barycenter M.μ X),
      inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hU_div : |‖p - barycenter M.μ U‖ ^ 2 - ‖p' - barycenter M.μ U‖ ^ 2| ≤
      16 * (P.card : ℝ) * ε * s * w / (M.μ X).toReal := by
    have h1 : |‖p - barycenter M.μ U‖ ^ 2 - ‖p' - barycenter M.μ U‖ ^ 2| ≤
        16 * (P.card : ℝ) * ε * s * w / (M.μ U).toReal :=
      (le_div_iff₀' hU_pos).mpr hsum_U
    exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) hX_pos hμX_le_μU)
  have hX_div : |‖p - barycenter M.μ X‖ ^ 2 - ‖p' - barycenter M.μ X‖ ^ 2| ≤
      2 * ε * s * w / (M.μ X).toReal := by
    have h1 : |‖p - barycenter M.μ X‖ ^ 2 - ‖p' - barycenter M.μ X‖ ^ 2| ≤ 2 * ε * w ^ 2 / (M.μ X).toReal :=
      (le_div_iff₀' hX_pos).mpr hsum_X
    have h2 : 2 * ε * w ^ 2 ≤ 2 * ε * s * w := by
      nlinarith [mul_nonneg (mul_nonneg hε_nn hw.le) (sub_nonneg.mpr hws)]
    exact le_trans h1 (div_le_div_of_nonneg_right h2 (le_of_lt hX_pos))
  have h2abs : 2 * |inner ℝ (p - p') (barycenter M.μ X - barycenter M.μ U)| ≤
      (16 * (P.card : ℝ) + 2) * ε * s * w / (M.μ X).toReal := by
    have h1 : |2 * inner ℝ (p - p') (barycenter M.μ X - barycenter M.μ U)| =
        2 * |inner ℝ (p - p') (barycenter M.μ X - barycenter M.μ U)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← h1, hid2]
    calc |(‖p - barycenter M.μ U‖ ^ 2 - ‖p' - barycenter M.μ U‖ ^ 2) -
            (‖p - barycenter M.μ X‖ ^ 2 - ‖p' - barycenter M.μ X‖ ^ 2)|
        ≤ |‖p - barycenter M.μ U‖ ^ 2 - ‖p' - barycenter M.μ U‖ ^ 2| +
          |‖p - barycenter M.μ X‖ ^ 2 - ‖p' - barycenter M.μ X‖ ^ 2| := abs_sub _ _
      _ ≤ 16 * (P.card : ℝ) * ε * s * w / (M.μ X).toReal + 2 * ε * s * w / (M.μ X).toReal :=
          add_le_add hU_div hX_div
      _ = (16 * (P.card : ℝ) + 2) * ε * s * w / (M.μ X).toReal := by ring
  have hfinal : (16 * (P.card : ℝ) + 2) * ε * s * w / (M.μ X).toReal =
      2 * (((8 * (P.card : ℝ) + 1) * ε / (M.μ X).toReal) * s * w) := by ring
  linarith

end Erdos655.PTS
