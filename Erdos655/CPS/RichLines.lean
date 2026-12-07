module

public import Erdos655.CPS.Flat
public import Erdos655.CPS.Bezout
public import Erdos655.CPS.Induct

@[expose] public section

/-!
# CPS L10: few rich lines (Guth–Katz key lemma)

`few_rich_lines : FewRichLines`. Let `P` be irreducible of degree `d ≠ 1`, `Z P` not a regulus,
and `ℒ` a finite family of lines in `Z P`. A line is *rich* when more than `32 d` of its points
lie on another line of `ℒ`. Then at most `150 d²` lines are rich.

Proof (blueprint §3 L10), first for `∂₀P ≠ 0` (`few_rich_lines_core`):
* rich lines inside `Z(∂₀P)`: `≤ (d + d)² = 4 d²` (L3; `P ∤ ∂₀P` by degree);
* rich lines off `Z(∂₀P)` with `A, B, C ≡ 0` on them (flat): more than `(d + 3d)² = 16 d²` of
  them give `P ∣ A, B, C` (L3), then L9 gives `d ≤ 1`;
* the other rich lines (hyperbolic): such a line has `> 32d - d - 3d = 28d` smooth 2-rich points
  where `A ≠ 0`; by L5 each has `N > 0` and zero `divMinors`, so the minors (degree `≤ 10d`)
  vanish on the line. More than `(d + 10d)² = 121 d²` of them give `P ∣ divMinors` (L3), then
  L6 and L7 at a hyperbolic point give `d ≤ 1` or a regulus.
Total `4 + 16 + 121 = 141 ≤ 150`.

General `P` (`few_rich_lines`): some `∂ᵢP ≠ 0` (`P` is not constant). The swap `σ = (0 i)` of
coordinates (`x ↦ x ∘ σ`) maps `P` to `rename σ P` with `∂₀ ≠ 0`, lines to lines, rich counts
to rich counts, and reguli to reguli (`GL₄` permutation matrix).

Everything runs over `RCLike 𝕜` (`few_rich_linesK : FewRichLinesK 𝕜`): L5 gives
`N ≠ 0 ∧ IsSquare N` at a hyperbolic point, which feeds L6 (`local_double_rulingK`). The real
statements are corollaries; `few_rich_lines` is `few_rich_linesK` at `ℝ`.
-/

open MvPolynomial Finset

namespace Erdos655.CPS

open scoped Classical

local notation "ℝ³" => Fin 3 → ℝ
local notation "Ln3" => AffineSubspace ℝ (Fin 3 → ℝ)

section General

variable {𝕜 : Type*} [RCLike 𝕜]

set_option hygiene false in
local notation "𝕜³" => Fin 3 → 𝕜
set_option hygiene false in
local notation "LnK" => AffineSubspace 𝕜 (Fin 3 → 𝕜)

/-! ### Degrees -/

lemma totalDegree_ne_zero_of_irreducible {P : MvPolynomial (Fin 3) 𝕜} (hP : Irreducible P) :
    P.totalDegree ≠ 0 := by
  intro h
  rw [totalDegree_eq_zero_iff_eq_C] at h
  have hc : P.coeff 0 ≠ 0 := fun hc => hP.ne_zero (by rw [h, hc, map_zero])
  exact hP.not_isUnit (by rw [h]; exact (isUnit_iff_ne_zero.mpr hc).map C)

/-- A polynomial of positive degree has a nonzero partial derivative. -/
lemma exists_pderiv_ne_zero {P : MvPolynomial (Fin 3) 𝕜} (hP : P.totalDegree ≠ 0) :
    ∃ i, pderiv i P ≠ 0 := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  apply hP
  rw [totalDegree_eq_zero_iff_eq_C]
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra h'
      simp only [not_exists, ne_eq, not_not] at h'
      exact hm (Finsupp.ext fun j => (h' j).symm)
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have h' : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by rw [hcon i]; simp
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at h'
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact h''
    · exact absurd h'' (Nat.cast_add_one_ne_zero _)

/-- A nonzero partial derivative has smaller total degree. -/
lemma totalDegree_pderiv_lt {P : MvPolynomial (Fin 3) 𝕜} (i : Fin 3) (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e)
  have hc : P.coeff (m + Finsupp.single i 1) ≠ 0 := by
    have h' := mem_support_iff.mp hm
    rw [coeff_pderiv] at h'
    exact left_ne_zero_of_mul h'
  have hle := le_totalDegree (mem_support_iff.mpr hc)
  have hsum : ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have hdeg : (pderiv i P).totalDegree = m.sum fun _ e => e := hmax
  omega

lemma not_dvd_pderiv {P : MvPolynomial (Fin 3) 𝕜} {i : Fin 3} (h : pderiv i P ≠ 0) :
    ¬ P ∣ pderiv i P := by
  rintro ⟨q, hq⟩
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact h (map_zero _)
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact h hq
  have hlt := totalDegree_pderiv_lt i h
  rw [hq, totalDegree_mul_of_isDomain hP0 hq0] at hlt
  omega

lemma add_sq_le {d e c K : ℕ} (h : e ≤ c * d) (hK : (c + 1) ^ 2 = K) :
    (d + e) ^ 2 ≤ K * d ^ 2 := by
  subst hK
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by rw [add_mul, one_mul]; linarith) 2

/-! ### Counting -/

lemma card_le_three {α : Type*} [DecidableEq α] (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    s.card ≤ (s.filter p).card + (s.filter fun x => ¬ p x ∧ q x).card +
      (s.filter fun x => ¬ p x ∧ ¬ q x).card := by
  have h1 : s ⊆ (s.filter p ∪ s.filter fun x => ¬ p x ∧ q x) ∪
      s.filter fun x => ¬ p x ∧ ¬ q x := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  calc s.card ≤ _ := Finset.card_le_card h1
    _ ≤ (s.filter p ∪ s.filter fun x => ¬ p x ∧ q x).card +
        (s.filter fun x => ¬ p x ∧ ¬ q x).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _

/-- The points of `L` on another line of `ℒ`, as a finset of size `richOn ℒ L`. -/
lemma exists_richFinsetK {ℒ : Finset LnK} {L : LnK} (hL : IsLineK L)
    (hℒ : ∀ L' ∈ ℒ, IsLineK L') :
    ∃ T : Finset 𝕜³, (∀ z ∈ T, z ∈ L ∧ ∃ L' ∈ ℒ, L' ≠ L ∧ z ∈ L') ∧ T.card = richOn ℒ L := by
  have hfin : {p : 𝕜³ | p ∈ L ∧ ∃ L' ∈ ℒ, L' ≠ L ∧ p ∈ L'}.Finite :=
    (Finset.finite_toSet _).subset (richSet_subsetK hL hℒ)
  exact ⟨hfin.toFinset, fun z hz => hfin.mem_toFinset.mp hz,
    (Set.ncard_eq_toFinset_card _ hfin).symm⟩

/-! ### One rich line -/

/-- A rich line off `Z(∂₀P)` that is not flat carries a hyperbolic point, and the minors vanish
on it. -/
lemma rich_line_hyperbolicK {P : MvPolynomial (Fin 3) 𝕜} {ℒ : Finset LnK}
    (hℒ : ∀ L ∈ ℒ, IsLineK L ∧ (L : Set 𝕜³) ⊆ zeroSet P) {L : LnK} (hLm : L ∈ ℒ)
    (hrich : 32 * P.totalDegree < richOn ℒ L)
    (hδ : ¬ (L : Set 𝕜³) ⊆ zeroSet (pderiv 0 P))
    (hflat : ¬ ∀ i, (L : Set 𝕜³) ⊆ zeroSet (f2coef P i)) :
    (∀ k, (L : Set 𝕜³) ⊆ zeroSet (divMinors P k)) ∧
      ∃ z ∈ zeroSet P, eval z (pderiv 0 P) ≠ 0 ∧ eval z (disc2 P) ≠ 0 ∧
        IsSquare (eval z (disc2 P)) := by
  obtain ⟨hL, hLP⟩ := hℒ L hLm
  obtain ⟨i, hi⟩ := not_forall.mp hflat
  obtain ⟨T, hT, hTc⟩ := exists_richFinsetK hL fun L' h => (hℒ L' h).1
  have hr : 32 * P.totalDegree < T.card := by rw [hTc]; exact hrich
  have hsplit : T.card ≤ (T.filter fun z => eval z (pderiv 0 P) = 0).card +
      (T.filter fun z => ¬ eval z (pderiv 0 P) = 0 ∧ eval z (f2coef P i) = 0).card +
      (T.filter fun z => ¬ eval z (pderiv 0 P) = 0 ∧ ¬ eval z (f2coef P i) = 0).card :=
    card_le_three T _ _
  have h1 := card_inter_le_of_not_subsetK hL hδ (T.filter fun z => eval z (pderiv 0 P) = 0)
    fun z hz => ⟨(hT z (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩
  have h2 := card_inter_le_of_not_subsetK hL hi
    (T.filter fun z => ¬ eval z (pderiv 0 P) = 0 ∧ eval z (f2coef P i) = 0)
    fun z hz => ⟨(hT z (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2.2⟩
  have hd1 := totalDegree_pderiv_le 0 P
  have hd2 := totalDegree_f2coef_le P i
  have h3 : 28 * P.totalDegree <
      (T.filter fun z => ¬ eval z (pderiv 0 P) = 0 ∧ ¬ eval z (f2coef P i) = 0).card := by
    omega
  have hhyp : ∀ z ∈ T.filter fun z => ¬ eval z (pderiv 0 P) = 0 ∧ ¬ eval z (f2coef P i) = 0,
      z ∈ L ∧ z ∈ zeroSet P ∧ eval z (pderiv 0 P) ≠ 0 ∧ eval z (disc2 P) ≠ 0 ∧
        IsSquare (eval z (disc2 P)) ∧ ∀ k, eval z (divMinors P k) = 0 := by
    intro z hz
    obtain ⟨hzT, hz0, hzA⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzL, L', hL'm, hne, hzL'⟩ := hT z hzT
    have hzP : z ∈ zeroSet P := hLP hzL
    rcases two_lines_dichotomyK hzP hz0 hL (hℒ L' hL'm).1 (Ne.symm hne) hzL hzL' hLP
        (hℒ L' hL'm).2 with hf | ⟨hN, hS, hM⟩
    · exact absurd (hf i) hzA
    · exact ⟨hzL, hzP, hz0, hN, hS, hM⟩
  refine ⟨fun k => ?_, ?_⟩
  · by_contra hk
    have h4 := card_inter_le_of_not_subsetK hL hk
      (T.filter fun z => ¬ eval z (pderiv 0 P) = 0 ∧ ¬ eval z (f2coef P i) = 0)
      fun z hz => ⟨(hhyp z hz).1, (hhyp z hz).2.2.2.2.2 k⟩
    have h5 := totalDegree_divMinors_le P k
    omega
  · obtain ⟨z, hz⟩ : (T.filter fun z => ¬ eval z (pderiv 0 P) = 0 ∧
        ¬ eval z (f2coef P i) = 0).Nonempty :=
      Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h3)
    obtain ⟨-, hzP, hz0, hN, hS, -⟩ := hhyp z hz
    exact ⟨z, hzP, hz0, hN, hS⟩

/-! ### The three classes of rich lines -/

/-- Lines in `Z P ∩ Z(∂₀P)`: at most `4 d²`. -/
lemma card_sing_leK {P : MvPolynomial (Fin 3) 𝕜} (hP : Irreducible P) (h0 : pderiv 0 P ≠ 0)
    (S : Finset LnK)
    (hS : ∀ L ∈ S, IsLineK L ∧ (L : Set 𝕜³) ⊆ zeroSet P ∧
      (L : Set 𝕜³) ⊆ zeroSet (pderiv 0 P)) :
    S.card ≤ 4 * P.totalDegree ^ 2 := by
  have h := card_common_lines_le_of_irreducibleK hP (not_dvd_pderiv h0) S fun L hL =>
    ⟨(hS L hL).1, fun x hx => ⟨(hS L hL).2.1 hx, (hS L hL).2.2 hx⟩⟩
  exact h.trans (add_sq_le (c := 1) (by rw [one_mul]; exact totalDegree_pderiv_le 0 P)
    (by norm_num))

/-- Flat lines with a smooth point: at most `16 d²` unless `d ≤ 1`. -/
lemma card_flat_leK {P : MvPolynomial (Fin 3) 𝕜} (hP : Irreducible P)
    (hle1 : ¬ P.totalDegree ≤ 1) (S : Finset LnK)
    (hS : ∀ L ∈ S, IsLineK L ∧ (L : Set 𝕜³) ⊆ zeroSet P ∧
      ¬ (L : Set 𝕜³) ⊆ zeroSet (pderiv 0 P) ∧ ∀ i, (L : Set 𝕜³) ⊆ zeroSet (f2coef P i)) :
    S.card ≤ 16 * P.totalDegree ^ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hdiv : ∀ i, P ∣ f2coef P i := fun i => by
    by_contra hi
    have h := card_common_lines_le_of_irreducibleK hP hi S fun L hL =>
      ⟨(hS L hL).1, fun x hx => ⟨(hS L hL).2.1 hx, (hS L hL).2.2.2 i hx⟩⟩
    have h' := add_sq_le (c := 3) (K := 16) (totalDegree_f2coef_le P i) (by norm_num)
    exact absurd (h.trans h') (not_le.mpr hlt)
  obtain ⟨L, hL⟩ : S.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
  obtain ⟨-, hLP, hδ, -⟩ := hS L hL
  obtain ⟨z, hzL, hz⟩ := Set.not_subset.mp hδ
  exact hle1 (totalDegree_le_one_of_flat hP hdiv (hLP hzL) hz)

/-- Hyperbolic lines: at most `121 d²` unless `d ≤ 1` or `Z P` is a regulus. -/
lemma card_hyp_leK {P : MvPolynomial (Fin 3) 𝕜} (hP : Irreducible P)
    (hle1 : ¬ P.totalDegree ≤ 1) (hreg : ¬ ∃ R : Set 𝕜³, IsRegulusK R ∧ zeroSet P = R)
    (S : Finset LnK)
    (hS : ∀ L ∈ S, IsLineK L ∧ (L : Set 𝕜³) ⊆ zeroSet P ∧
      (∀ k, (L : Set 𝕜³) ⊆ zeroSet (divMinors P k)) ∧
      ∃ z ∈ zeroSet P, eval z (pderiv 0 P) ≠ 0 ∧ eval z (disc2 P) ≠ 0 ∧
        IsSquare (eval z (disc2 P))) :
    S.card ≤ 121 * P.totalDegree ^ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hdiv : ∀ k, P ∣ divMinors P k := fun k => by
    by_contra hk
    have h := card_common_lines_le_of_irreducibleK hP hk S fun L hL =>
      ⟨(hS L hL).1, fun x hx => ⟨(hS L hL).2.1 hx, (hS L hL).2.2.1 k hx⟩⟩
    have h' := add_sq_le (c := 10) (K := 121) (totalDegree_divMinors_le P k) (by norm_num)
    exact absurd (h.trans h') (not_le.mpr hlt)
  obtain ⟨L, hL⟩ : S.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
  obtain ⟨-, -, -, z, hzP, hz0, hN, hsq⟩ := hS L hL
  rcases plane_or_regulus_of_double_rulingK hP hzP hz0 (local_double_rulingK hdiv hzP hz0 hN hsq)
    with h | h
  · exact hle1 h
  · exact hreg h

/-! ### L10 when `∂₀P ≠ 0` -/

theorem few_rich_lines_coreK {P : MvPolynomial (Fin 3) 𝕜} (hP : Irreducible P)
    (hpl : P.totalDegree ≠ 1) (hreg : ¬ ∃ R : Set 𝕜³, IsRegulusK R ∧ zeroSet P = R)
    (h0 : pderiv 0 P ≠ 0) (ℒ : Finset LnK)
    (hℒ : ∀ L ∈ ℒ, IsLineK L ∧ (L : Set 𝕜³) ⊆ zeroSet P) :
    (ℒ.filter fun L => 32 * P.totalDegree < richOn ℒ L).card ≤ 150 * P.totalDegree ^ 2 := by
  have hle1 : ¬ P.totalDegree ≤ 1 := by
    have := totalDegree_ne_zero_of_irreducible hP
    omega
  obtain ⟨Rich, hRich⟩ : ∃ Rich : Finset LnK,
      Rich = ℒ.filter fun L => 32 * P.totalDegree < richOn ℒ L := ⟨_, rfl⟩
  rw [← hRich]
  have hmem : ∀ L ∈ Rich, L ∈ ℒ ∧ 32 * P.totalDegree < richOn ℒ L := fun L hL => by
    rw [hRich] at hL
    exact Finset.mem_filter.mp hL
  have hsplit : Rich.card ≤
      (Rich.filter fun L : LnK => (L : Set 𝕜³) ⊆ zeroSet (pderiv 0 P)).card +
      (Rich.filter fun L : LnK => ¬ (L : Set 𝕜³) ⊆ zeroSet (pderiv 0 P) ∧
        ∀ i, (L : Set 𝕜³) ⊆ zeroSet (f2coef P i)).card +
      (Rich.filter fun L : LnK => ¬ (L : Set 𝕜³) ⊆ zeroSet (pderiv 0 P) ∧
        ¬ ∀ i, (L : Set 𝕜³) ⊆ zeroSet (f2coef P i)).card :=
    card_le_three Rich _ _
  have h₀ := card_sing_leK hP h0
    (Rich.filter fun L : LnK => (L : Set 𝕜³) ⊆ zeroSet (pderiv 0 P)) fun L hL => by
      obtain ⟨hLR, hLδ⟩ := Finset.mem_filter.mp hL
      exact ⟨(hℒ L (hmem L hLR).1).1, (hℒ L (hmem L hLR).1).2, hLδ⟩
  have h₁ := card_flat_leK hP hle1 (Rich.filter fun L : LnK =>
      ¬ (L : Set 𝕜³) ⊆ zeroSet (pderiv 0 P) ∧ ∀ i, (L : Set 𝕜³) ⊆ zeroSet (f2coef P i))
    fun L hL => by
      obtain ⟨hLR, hLδ, hLA⟩ := Finset.mem_filter.mp hL
      exact ⟨(hℒ L (hmem L hLR).1).1, (hℒ L (hmem L hLR).1).2, hLδ, hLA⟩
  have h₂ := card_hyp_leK hP hle1 hreg (Rich.filter fun L : LnK =>
      ¬ (L : Set 𝕜³) ⊆ zeroSet (pderiv 0 P) ∧ ¬ ∀ i, (L : Set 𝕜³) ⊆ zeroSet (f2coef P i))
    fun L hL => by
      obtain ⟨hLR, hLδ, hLA⟩ := Finset.mem_filter.mp hL
      obtain ⟨hLm, hr⟩ := hmem L hLR
      obtain ⟨hM, hz⟩ := rich_line_hyperbolicK hℒ hLm hr hLδ hLA
      exact ⟨(hℒ L hLm).1, (hℒ L hLm).2, hM, hz⟩
  have hsum := hsplit.trans (add_le_add (add_le_add h₀ h₁) h₂)
  omega

/-! ### Coordinate swaps -/

/-- The coordinate permutation `x ↦ x ∘ σ` of `𝕜³`. -/
noncomputable def permL (σ : Equiv.Perm (Fin 3)) : 𝕜³ ≃ₗ[𝕜] 𝕜³ :=
  LinearEquiv.funCongrLeft 𝕜 𝕜 σ

@[simp] lemma permL_apply (σ : Equiv.Perm (Fin 3)) (x : 𝕜³) (j : Fin 3) :
    permL σ x j = x (σ j) := rfl

lemma permL_permL {σ : Equiv.Perm (Fin 3)} (hσ : ∀ j, σ (σ j) = j) (x : 𝕜³) :
    permL σ (permL σ x) = x := by
  funext j
  simp only [permL_apply, hσ]

/-- The image of an affine subspace under `permL σ`. -/
noncomputable def mapL (σ : Equiv.Perm (Fin 3)) (L : LnK) : LnK :=
  L.map (permL (𝕜 := 𝕜) σ : 𝕜³ →ₗ[𝕜] 𝕜³).toAffineMap

lemma coe_mapL (σ : Equiv.Perm (Fin 3)) (L : LnK) :
    (mapL σ L : Set 𝕜³) = permL σ '' (L : Set 𝕜³) := by
  rw [mapL, AffineSubspace.coe_map]
  try rfl

lemma mem_mapL {σ : Equiv.Perm (Fin 3)} (hσ : ∀ j, σ (σ j) = j) {L : LnK} {p : 𝕜³} :
    p ∈ mapL σ L ↔ permL σ p ∈ L := by
  rw [← SetLike.mem_coe, coe_mapL]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [permL_permL hσ]
    exact hq
  · intro h
    exact ⟨permL σ p, h, permL_permL hσ p⟩

lemma mapL_mapL {σ : Equiv.Perm (Fin 3)} (hσ : ∀ j, σ (σ j) = j) (L : LnK) :
    mapL σ (mapL σ L) = L :=
  SetLike.ext fun p => by rw [mem_mapL hσ, mem_mapL hσ, permL_permL hσ]

lemma mapL_injective {σ : Equiv.Perm (Fin 3)} (hσ : ∀ j, σ (σ j) = j) :
    Function.Injective (mapL (𝕜 := 𝕜) σ) := fun a b h => by
  rw [← mapL_mapL hσ a, h, mapL_mapL hσ]

lemma isLineK_mapL (σ : Equiv.Perm (Fin 3)) {L : LnK} (hL : IsLineK L) :
    IsLineK (mapL σ L) := by
  unfold IsLineK at hL ⊢
  rw [mapL, AffineSubspace.map_direction, LinearMap.toAffineMap_linear,
    LinearEquiv.finrank_map_eq]
  exact hL

lemma eval_rename_perm (σ : Equiv.Perm (Fin 3)) (P : MvPolynomial (Fin 3) 𝕜) (x : 𝕜³) :
    eval x (rename σ P) = eval (permL σ x) P := by
  rw [eval_rename]
  try rfl

lemma mapL_subset_zeroSet {σ : Equiv.Perm (Fin 3)} (hσ : ∀ j, σ (σ j) = j)
    {P : MvPolynomial (Fin 3) 𝕜} {L : LnK} (h : (L : Set 𝕜³) ⊆ zeroSet P) :
    (mapL σ L : Set 𝕜³) ⊆ zeroSet (rename σ P) := fun p hp => by
  rw [mem_zeroSet, eval_rename_perm]
  exact h ((mem_mapL hσ).mp hp)

lemma totalDegree_rename_perm {σ : Equiv.Perm (Fin 3)} (hσ : ∀ j, σ (σ j) = j)
    (P : MvPolynomial (Fin 3) 𝕜) : (rename σ P).totalDegree = P.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h : rename σ (rename σ P) = P := by
    rw [rename_rename, show ((σ : Fin 3 → Fin 3) ∘ σ) = id from funext hσ, rename_id_apply]
  calc P.totalDegree = (rename σ (rename σ P)).totalDegree := by rw [h]
    _ ≤ (rename σ P).totalDegree := totalDegree_rename_le _ _

lemma pderiv_rename_ne_zero {σ : Equiv.Perm (Fin 3)} {i : Fin 3} (hi0 : σ i = 0)
    {P : MvPolynomial (Fin 3) 𝕜} (h : pderiv i P ≠ 0) : pderiv 0 (rename σ P) ≠ 0 := by
  rw [← hi0, pderiv_rename σ.injective]
  intro h'
  apply h
  apply rename_injective _ σ.injective
  rw [h', map_zero]

lemma richOn_mapL {σ : Equiv.Perm (Fin 3)} (hσ : ∀ j, σ (σ j) = j) (ℒ : Finset LnK)
    (L : LnK) : richOn (ℒ.image (mapL σ)) (mapL σ L) = richOn ℒ L := by
  have hset : {p : 𝕜³ | p ∈ mapL σ L ∧ ∃ L' ∈ ℒ.image (mapL σ), L' ≠ mapL σ L ∧ p ∈ L'} =
      permL σ '' {p : 𝕜³ | p ∈ L ∧ ∃ L' ∈ ℒ, L' ≠ L ∧ p ∈ L'} := by
    rw [Set.image_eq_preimage_of_inverse (f := permL σ) (g := permL σ) (permL_permL hσ)
      (permL_permL hσ)]
    ext p
    constructor
    · rintro ⟨hp, L'', hL'', hne, hpL''⟩
      obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL''
      exact ⟨(mem_mapL hσ).mp hp, L', hL', fun h => hne (congrArg (mapL σ) h),
        (mem_mapL hσ).mp hpL''⟩
    · rintro ⟨hp, L', hL', hne, hpL'⟩
      exact ⟨(mem_mapL hσ).mpr hp, mapL σ L', Finset.mem_image_of_mem _ hL',
        (mapL_injective hσ).ne hne, (mem_mapL hσ).mpr hpL'⟩
  exact (congrArg Set.ncard hset).trans (Set.ncard_image_of_injective _ (permL σ).injective)

lemma card_rich_le_mapL {σ : Equiv.Perm (Fin 3)} (hσ : ∀ j, σ (σ j) = j) (ℒ : Finset LnK)
    (d : ℕ) :
    (ℒ.filter fun L => 32 * d < richOn ℒ L).card ≤
      ((ℒ.image (mapL σ)).filter fun L => 32 * d < richOn (ℒ.image (mapL σ)) L).card := by
  refine Finset.card_le_card_of_injOn (mapL σ) (fun L hL => ?_)
    (fun a _ b _ h => mapL_injective hσ h)
  obtain ⟨hLm, hr⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ hLm, by rw [richOn_mapL hσ]; exact hr⟩)

/-- The permutation matrix of `τ` as an element of `GL₄(𝕜)`. -/
noncomputable def permGL (τ : Equiv.Perm (Fin 4)) : Matrix.GeneralLinearGroup (Fin 4) 𝕜 :=
  ⟨τ.permMatrix 𝕜, τ⁻¹.permMatrix 𝕜,
    by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩

lemma permGL_val (τ : Equiv.Perm (Fin 4)) : (permGL τ).val = τ.permMatrix 𝕜 := rfl

/-- A regulus pulled back by a coordinate permutation is a regulus. -/
lemma isRegulusK_preimage_permL (σ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 4))
    (hτ : ∀ p : 𝕜³, ![p 0, p 1, p 2, 1] ∘ τ = ![p (σ 0), p (σ 1), p (σ 2), 1])
    {R : Set 𝕜³} (hR : IsRegulusK R) : IsRegulusK (permL σ ⁻¹' R) := by
  obtain ⟨M, rfl⟩ := hR
  refine ⟨M * permGL τ, Set.ext fun p => ?_⟩
  have hv : (M * permGL τ).val.mulVec ![p 0, p 1, p 2, 1] =
      M.val.mulVec ![p (σ 0), p (σ 1), p (σ 2), 1] := by
    rw [Units.val_mul, permGL_val, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, hτ]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, permL_apply, hv]

lemma swap_vec (i : Fin 3) (p : 𝕜³) :
    ![p 0, p 1, p 2, 1] ∘ (Equiv.swap (0 : Fin 4) i.castSucc) =
      ![p (Equiv.swap 0 i 0), p (Equiv.swap 0 i 1), p (Equiv.swap 0 i 2), 1] := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

/-- L10 for `P` whose coordinate swap `rename σ P` has `∂₀ ≠ 0`. -/
theorem few_rich_lines_permK {σ : Equiv.Perm (Fin 3)} {τ : Equiv.Perm (Fin 4)}
    (hσ : ∀ j, σ (σ j) = j)
    (hτ : ∀ p : 𝕜³, ![p 0, p 1, p 2, 1] ∘ τ = ![p (σ 0), p (σ 1), p (σ 2), 1])
    {P : MvPolynomial (Fin 3) 𝕜} (hP : Irreducible P) (hpl : P.totalDegree ≠ 1)
    (hreg : ¬ ∃ R : Set 𝕜³, IsRegulusK R ∧ zeroSet P = R) (h0 : pderiv 0 (rename σ P) ≠ 0)
    (ℒ : Finset LnK) (hℒ : ∀ L ∈ ℒ, IsLineK L ∧ (L : Set 𝕜³) ⊆ zeroSet P) :
    (ℒ.filter fun L => 32 * P.totalDegree < richOn ℒ L).card ≤ 150 * P.totalDegree ^ 2 := by
  have hdeg := totalDegree_rename_perm hσ P
  have hP' : Irreducible (rename σ P) := (MulEquiv.irreducible_iff (renameEquiv 𝕜 σ)).mpr hP
  have hreg' : ¬ ∃ R : Set 𝕜³, IsRegulusK R ∧ zeroSet (rename σ P) = R := by
    rintro ⟨R, hR, hZ⟩
    refine hreg ⟨permL σ ⁻¹' R, isRegulusK_preimage_permL σ τ hτ hR, ?_⟩
    rw [← hZ]
    ext x
    simp only [Set.mem_preimage, mem_zeroSet, eval_rename_perm, permL_permL hσ]
  have hℒ' : ∀ L ∈ ℒ.image (mapL σ), IsLineK L ∧ (L : Set 𝕜³) ⊆ zeroSet (rename σ P) := by
    intro L' hL'
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
    exact ⟨isLineK_mapL σ (hℒ L hL).1, mapL_subset_zeroSet hσ (hℒ L hL).2⟩
  have h := few_rich_lines_coreK hP' (by rw [hdeg]; exact hpl) hreg' h0 _ hℒ'
  rw [hdeg] at h
  exact (card_rich_le_mapL hσ ℒ _).trans h

/-! ### L10 -/

/-- **CPS L10 over `RCLike 𝕜`** (Guth–Katz key lemma): `FewRichLinesK 𝕜`. -/
theorem few_rich_linesK : FewRichLinesK 𝕜 := by
  intro P hP hpl hreg ℒ hℒ
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero (totalDegree_ne_zero_of_irreducible hP)
  exact few_rich_lines_permK (σ := Equiv.swap 0 i) (τ := Equiv.swap 0 i.castSucc)
    (fun j => Equiv.swap_apply_self 0 i j) (swap_vec i) hP hpl hreg
    (pderiv_rename_ne_zero (Equiv.swap_apply_right 0 i) hi) ℒ hℒ

end General

/-! ### Real statements -/

lemma exists_richFinset {ℒ : Finset Ln3} {L : Ln3} (hL : IsLine3D L)
    (hℒ : ∀ L' ∈ ℒ, IsLine3D L') :
    ∃ T : Finset ℝ³, (∀ z ∈ T, z ∈ L ∧ ∃ L' ∈ ℒ, L' ≠ L ∧ z ∈ L') ∧ T.card = richOn ℒ L :=
  exists_richFinsetK hL hℒ

/-- A rich line off `Z(∂₀P)` that is not flat carries a hyperbolic point, and the minors vanish
on it. -/
lemma rich_line_hyperbolic {P : MvPolynomial (Fin 3) ℝ} {ℒ : Finset Ln3}
    (hℒ : ∀ L ∈ ℒ, IsLine3D L ∧ (L : Set ℝ³) ⊆ zeroSet P) {L : Ln3} (hLm : L ∈ ℒ)
    (hrich : 32 * P.totalDegree < richOn ℒ L)
    (hδ : ¬ (L : Set ℝ³) ⊆ zeroSet (pderiv 0 P))
    (hflat : ¬ ∀ i, (L : Set ℝ³) ⊆ zeroSet (f2coef P i)) :
    (∀ k, (L : Set ℝ³) ⊆ zeroSet (divMinors P k)) ∧
      ∃ z ∈ zeroSet P, eval z (pderiv 0 P) ≠ 0 ∧ 0 < eval z (disc2 P) := by
  obtain ⟨hM, z, hzP, hz0, hN, hS⟩ := rich_line_hyperbolicK hℒ hLm hrich hδ hflat
  exact ⟨hM, z, hzP, hz0, pos_of_ne_zero_isSquare hN hS⟩

/-- Lines in `Z P ∩ Z(∂₀P)`: at most `4 d²`. -/
lemma card_sing_le {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P) (h0 : pderiv 0 P ≠ 0)
    (S : Finset Ln3)
    (hS : ∀ L ∈ S, IsLine3D L ∧ (L : Set ℝ³) ⊆ zeroSet P ∧
      (L : Set ℝ³) ⊆ zeroSet (pderiv 0 P)) :
    S.card ≤ 4 * P.totalDegree ^ 2 :=
  card_sing_leK hP h0 S hS

/-- Flat lines with a smooth point: at most `16 d²` unless `d ≤ 1`. -/
lemma card_flat_le {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P)
    (hle1 : ¬ P.totalDegree ≤ 1) (S : Finset Ln3)
    (hS : ∀ L ∈ S, IsLine3D L ∧ (L : Set ℝ³) ⊆ zeroSet P ∧
      ¬ (L : Set ℝ³) ⊆ zeroSet (pderiv 0 P) ∧ ∀ i, (L : Set ℝ³) ⊆ zeroSet (f2coef P i)) :
    S.card ≤ 16 * P.totalDegree ^ 2 :=
  card_flat_leK hP hle1 S hS

/-- Hyperbolic lines: at most `121 d²` unless `d ≤ 1` or `Z P` is a regulus. -/
lemma card_hyp_le {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P)
    (hle1 : ¬ P.totalDegree ≤ 1) (hreg : ¬ ∃ R : Set ℝ³, IsRegulus R ∧ zeroSet P = R)
    (S : Finset Ln3)
    (hS : ∀ L ∈ S, IsLine3D L ∧ (L : Set ℝ³) ⊆ zeroSet P ∧
      (∀ k, (L : Set ℝ³) ⊆ zeroSet (divMinors P k)) ∧
      ∃ z ∈ zeroSet P, eval z (pderiv 0 P) ≠ 0 ∧ 0 < eval z (disc2 P)) :
    S.card ≤ 121 * P.totalDegree ^ 2 :=
  card_hyp_leK hP hle1 hreg S fun L hL => by
    obtain ⟨h1, h2, h3, z, hzP, hz0, hN⟩ := hS L hL
    exact ⟨h1, h2, h3, z, hzP, hz0, hN.ne', ⟨_, (Real.mul_self_sqrt hN.le).symm⟩⟩

theorem few_rich_lines_core {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P)
    (hpl : P.totalDegree ≠ 1) (hreg : ¬ ∃ R : Set ℝ³, IsRegulus R ∧ zeroSet P = R)
    (h0 : pderiv 0 P ≠ 0) (ℒ : Finset Ln3)
    (hℒ : ∀ L ∈ ℒ, IsLine3D L ∧ (L : Set ℝ³) ⊆ zeroSet P) :
    (ℒ.filter fun L => 32 * P.totalDegree < richOn ℒ L).card ≤ 150 * P.totalDegree ^ 2 :=
  few_rich_lines_coreK hP hpl hreg h0 ℒ hℒ

lemma isLine3D_mapL (σ : Equiv.Perm (Fin 3)) {L : Ln3} (hL : IsLine3D L) :
    IsLine3D (mapL σ L) :=
  isLineK_mapL σ hL

/-- A regulus pulled back by a coordinate permutation is a regulus. -/
lemma isRegulus_preimage_permL (σ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 4))
    (hτ : ∀ p : ℝ³, ![p 0, p 1, p 2, 1] ∘ τ = ![p (σ 0), p (σ 1), p (σ 2), 1])
    {R : Set ℝ³} (hR : IsRegulus R) : IsRegulus (permL σ ⁻¹' R) :=
  isRegulusK_preimage_permL σ τ hτ hR

/-- L10 for `P` whose coordinate swap `rename σ P` has `∂₀ ≠ 0`. -/
theorem few_rich_lines_perm {σ : Equiv.Perm (Fin 3)} {τ : Equiv.Perm (Fin 4)}
    (hσ : ∀ j, σ (σ j) = j)
    (hτ : ∀ p : ℝ³, ![p 0, p 1, p 2, 1] ∘ τ = ![p (σ 0), p (σ 1), p (σ 2), 1])
    {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P) (hpl : P.totalDegree ≠ 1)
    (hreg : ¬ ∃ R : Set ℝ³, IsRegulus R ∧ zeroSet P = R) (h0 : pderiv 0 (rename σ P) ≠ 0)
    (ℒ : Finset Ln3) (hℒ : ∀ L ∈ ℒ, IsLine3D L ∧ (L : Set ℝ³) ⊆ zeroSet P) :
    (ℒ.filter fun L => 32 * P.totalDegree < richOn ℒ L).card ≤ 150 * P.totalDegree ^ 2 :=
  few_rich_lines_permK hσ hτ hP hpl hreg h0 ℒ hℒ

/-- **CPS L10** (Guth–Katz key lemma): `FewRichLines`. -/
theorem few_rich_lines : FewRichLines := few_rich_linesK

end Erdos655.CPS
