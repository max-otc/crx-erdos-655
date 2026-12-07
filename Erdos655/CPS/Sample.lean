module

public import Mathlib

@[expose] public section

/-!
# CPS L11: sampling by finite sums

`exists_sample₂`: from an index set `I` with sets `H i ⊆ U` of size `≥ 10 N / ρ`, a subset
`S ⊆ U` with `|S| ≤ 2 ρ |U|` meets all but `|I| / (2N)` of the `H i` in at least `N` elements.
`exists_sample` is the case `I = U`.

Proof by averaging over all subsets `t ⊆ U` with the Bernoulli weight
`w t = ρ ^ |t| (1 - ρ) ^ |U \ t|` (`Finset.prod_add` gives `∑ w = 1` and the moments). No measure
theory: Chebyshev and Markov are pointwise inequalities summed against `w`.
-/

open Finset

namespace Erdos655.CPS

variable {α : Type*} [DecidableEq α]

/-- Bernoulli weight of `t ⊆ U`: `p ^ |t| (1 - p) ^ |U \ t|`. -/
noncomputable def bWeight (p : ℝ) (U t : Finset α) : ℝ :=
  (∏ _j ∈ t, p) * ∏ _j ∈ U \ t, (1 - p)

lemma bWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (U t : Finset α) :
    0 ≤ bWeight p U t :=
  mul_nonneg (prod_nonneg fun _ _ => hp0) (prod_nonneg fun _ _ => sub_nonneg.mpr hp1)

/-- `∑_{t ⊆ U} w t [B ⊆ t] = p ^ |B|` for `B ⊆ U`. -/
lemma sum_bWeight_subset (p : ℝ) {U B : Finset α} (hB : B ⊆ U) :
    ∑ t ∈ U.powerset, bWeight p U t * (if B ⊆ t then 1 else 0) = p ^ B.card := by
  have hpt : ∀ t ∈ U.powerset, bWeight p U t * (if B ⊆ t then 1 else 0) =
      (∏ _j ∈ t, p) * ∏ j ∈ U \ t, ((1 - p) * if j ∈ B then 0 else 1) := by
    intro t _
    unfold bWeight
    by_cases hBt : B ⊆ t
    · rw [ite_eq_left hBt, mul_one]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      have hjB : j ∉ B := fun hjB => (mem_sdiff.mp hj).2 (hBt hjB)
      rw [ite_eq_right hjB, mul_one]
    · rw [ite_eq_right hBt, mul_zero]
      obtain ⟨j, hjB, hjt⟩ := not_subset.mp hBt
      have hj : j ∈ U \ t := mem_sdiff.mpr ⟨hB hjB, hjt⟩
      rw [prod_eq_zero hj (by rw [ite_eq_left hjB, mul_zero]), mul_zero]
  calc ∑ t ∈ U.powerset, bWeight p U t * (if B ⊆ t then 1 else 0)
      = ∑ t ∈ U.powerset, (∏ _j ∈ t, p) * ∏ j ∈ U \ t, ((1 - p) * if j ∈ B then 0 else 1) :=
        sum_congr rfl hpt
    _ = ∏ j ∈ U, (p + (1 - p) * if j ∈ B then 0 else 1) :=
        (prod_add (fun _ => p) (fun j => (1 - p) * if j ∈ B then 0 else 1) U).symm
    _ = ∏ j ∈ U, (if j ∈ B then p else 1) :=
        prod_congr rfl fun j _ => by split_ifs <;> ring
    _ = p ^ B.card := by
        rw [prod_ite_mem, inter_eq_right.mpr hB, prod_const]

lemma sum_bWeight (p : ℝ) (U : Finset α) : ∑ t ∈ U.powerset, bWeight p U t = 1 := by
  have h := sum_bWeight_subset p (empty_subset U)
  simpa using h

lemma sum_bWeight_mem (p : ℝ) {U : Finset α} {x : α} (hx : x ∈ U) :
    ∑ t ∈ U.powerset, bWeight p U t * (if x ∈ t then 1 else 0) = p := by
  have h := sum_bWeight_subset p (singleton_subset_iff.mpr hx)
  simpa [singleton_subset_iff] using h

lemma sum_bWeight_mem_mem (p : ℝ) {U : Finset α} {x y : α} (hx : x ∈ U) (hy : y ∈ U) :
    ∑ t ∈ U.powerset, bWeight p U t * ((if x ∈ t then 1 else 0) * (if y ∈ t then 1 else 0)) =
      p ^ 2 + (if x = y then p - p ^ 2 else 0) := by
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    have h1 : ∑ t ∈ U.powerset, bWeight p U t *
        ((if x ∈ t then (1 : ℝ) else 0) * (if x ∈ t then 1 else 0)) =
        ∑ t ∈ U.powerset, bWeight p U t * (if x ∈ t then 1 else 0) :=
      sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [h1, sum_bWeight_mem p hx]
    ring
  · have hB : ({x, y} : Finset α) ⊆ U := insert_subset hx (singleton_subset_iff.mpr hy)
    have h := sum_bWeight_subset p hB
    rw [card_pair hxy] at h
    rw [ite_eq_right hxy, add_zero, ← h]
    refine sum_congr rfl fun t _ => ?_
    simp only [insert_subset_iff, singleton_subset_iff]
    split_ifs <;> simp_all

/-- `|A ∩ t|` as a sum of indicators. -/
lemma card_inter_eq_sum (A t : Finset α) :
    ((A ∩ t).card : ℝ) = ∑ x ∈ A, (if x ∈ t then 1 else 0) := by
  rw [sum_boole, filter_mem_eq_inter]

/-- First moment: `∑ w t |A ∩ t| = p |A|`. -/
lemma sum_bWeight_card_inter (p : ℝ) {U A : Finset α} (hA : A ⊆ U) :
    ∑ t ∈ U.powerset, bWeight p U t * ((A ∩ t).card : ℝ) = p * A.card := by
  simp_rw [card_inter_eq_sum, mul_sum]
  rw [sum_comm]
  rw [sum_congr rfl fun x hx => sum_bWeight_mem p (hA hx)]
  rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Second moment: `∑ w t |A ∩ t| ^ 2 = p ^ 2 |A| ^ 2 + (p - p ^ 2) |A|`. -/
lemma sum_bWeight_card_inter_sq (p : ℝ) {U A : Finset α} (hA : A ⊆ U) :
    ∑ t ∈ U.powerset, bWeight p U t * ((A ∩ t).card : ℝ) ^ 2 =
      p ^ 2 * (A.card : ℝ) ^ 2 + (p - p ^ 2) * A.card := by
  have hsq : ∀ t, ((A ∩ t).card : ℝ) ^ 2 =
      ∑ x ∈ A, ∑ y ∈ A, (if x ∈ t then 1 else 0) * (if y ∈ t then 1 else 0) := by
    intro t
    rw [card_inter_eq_sum, sq, sum_mul_sum]
  simp_rw [hsq, mul_sum]
  rw [sum_comm]
  rw [sum_congr rfl fun x _ => sum_comm]
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_bWeight_mem_mem p (hA hx) (hA hy)]
  rw [sum_congr rfl fun x hx => by rw [sum_add_distrib, sum_ite_eq, ite_eq_left hx, sum_const,
    nsmul_eq_mul]]
  rw [sum_const, nsmul_eq_mul]
  ring

/-- Variance: `∑ w t (|A ∩ t| - p |A|) ^ 2 ≤ p |A|`. -/
lemma sum_bWeight_var_le (p : ℝ) {U A : Finset α} (hA : A ⊆ U) :
    ∑ t ∈ U.powerset, bWeight p U t * (((A ∩ t).card : ℝ) - p * A.card) ^ 2 ≤ p * A.card := by
  have hexp : ∀ t, bWeight p U t * (((A ∩ t).card : ℝ) - p * A.card) ^ 2 =
      bWeight p U t * ((A ∩ t).card : ℝ) ^ 2
        - 2 * (p * A.card) * (bWeight p U t * ((A ∩ t).card : ℝ))
        + (p * A.card) ^ 2 * bWeight p U t := fun t => by ring
  rw [sum_congr rfl fun t _ => hexp t, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_bWeight_card_inter_sq p hA, sum_bWeight_card_inter p hA, sum_bWeight, mul_one]
  have : 0 ≤ p ^ 2 * A.card := by positivity
  nlinarith

/-- Chebyshev: if `10 N ≤ p |A|` then `∑ w t [|A ∩ t| < N] ≤ 10 / (81 N)`. -/
lemma sum_bWeight_lt_le {p N : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hN : 0 < N) {U A : Finset α}
    (hA : A ⊆ U) (hAN : 10 * N ≤ p * A.card) :
    ∑ t ∈ U.powerset, bWeight p U t * (if ((A ∩ t).card : ℝ) < N then 1 else 0) ≤
      10 / (81 * N) := by
  set μ := p * (A.card : ℝ) with hμ
  have hμN : 0 < μ - N := by linarith
  have hpt : ∀ t ∈ U.powerset, bWeight p U t * (if ((A ∩ t).card : ℝ) < N then 1 else 0) ≤
      bWeight p U t * (((A ∩ t).card : ℝ) - μ) ^ 2 / (μ - N) ^ 2 := by
    intro t _
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (bWeight_nonneg hp0 hp1 U t)
    rw [le_div_iff₀ (by positivity)]
    split_ifs with h
    · rw [one_mul]
      nlinarith
    · rw [zero_mul]; positivity
  calc ∑ t ∈ U.powerset, bWeight p U t * (if ((A ∩ t).card : ℝ) < N then 1 else 0)
      ≤ ∑ t ∈ U.powerset, bWeight p U t * (((A ∩ t).card : ℝ) - μ) ^ 2 / (μ - N) ^ 2 :=
        sum_le_sum hpt
    _ = (∑ t ∈ U.powerset, bWeight p U t * (((A ∩ t).card : ℝ) - μ) ^ 2) / (μ - N) ^ 2 := by
        rw [sum_div]
    _ ≤ μ / (μ - N) ^ 2 := by
        gcongr
        exact sum_bWeight_var_le p hA
    _ ≤ 10 / (81 * N) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- Markov for an indicator: `[Y > c] ≤ Y / c` for `Y ≥ 0`, `c > 0`. -/
lemma ind_gt_le_div {Y c : ℝ} (hY : 0 ≤ Y) (hc : 0 < c) :
    (if c < Y then (1 : ℝ) else 0) ≤ Y / c := by
  split_ifs with h
  · rw [le_div_iff₀ hc, one_mul]; exact h.le
  · positivity

/-- **CPS L11 (sampling), two-set form.** `I` an index set, `U` a ground set, `H i ⊆ U` with
`10 N ≤ ρ |H i|` for `i ∈ I`. Some `S ⊆ U` has `|S| ≤ 2 ρ |U|`, and at most `|I| / (2N)`
elements `i ∈ I` have `|H i ∩ S| < N`. -/
theorem exists_sample₂ {I U : Finset α} (H : α → Finset α) {ρ N : ℝ} (hρ : 0 < ρ ∧ ρ ≤ 1)
    (hN : 0 < N) (hHU : ∀ i ∈ I, H i ⊆ U) (hH : ∀ i ∈ I, 10 * N ≤ ρ * (H i).card) :
    ∃ S ⊆ U, (S.card : ℝ) ≤ 2 * ρ * U.card ∧
      (((I.filter fun i => ((H i ∩ S).card : ℝ) < N).card : ℝ) ≤ I.card / (2 * N)) := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  rcases I.eq_empty_or_nonempty with hI | hI
  · subst hI
    refine ⟨∅, empty_subset _, ?_, by simp⟩
    rw [card_empty, Nat.cast_zero]
    positivity
  have hIpos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  obtain ⟨i₀, hi₀⟩ := hI
  have hHpos : (0 : ℝ) < (H i₀).card := by
    have h1 := mul_le_mul_of_nonneg_right hρ1 (Nat.cast_nonneg (α := ℝ) (H i₀).card)
    linarith [hH i₀ hi₀]
  have hUpos : (0 : ℝ) < U.card :=
    lt_of_lt_of_le hHpos (by exact_mod_cast card_le_card (hHU i₀ hi₀))
  set w : Finset α → ℝ := bWeight ρ U with hw
  have hw0 : ∀ t, 0 ≤ w t := bWeight_nonneg hρ0.le hρ1 U
  -- under-hit count
  set u : Finset α → ℝ := fun t => ((I.filter fun i => ((H i ∩ t).card : ℝ) < N).card : ℝ)
    with hu
  have hu_sum : ∀ t, u t = ∑ i ∈ I, (if ((H i ∩ t).card : ℝ) < N then 1 else 0) := by
    intro t; rw [hu, sum_boole]
  have hu0 : ∀ t, 0 ≤ u t := fun t => Nat.cast_nonneg _
  -- E[u] ≤ 10 |I| / (81 N)
  have hEu : ∑ t ∈ U.powerset, w t * u t ≤ I.card * (10 / (81 * N)) := by
    simp_rw [hu_sum, mul_sum]
    rw [sum_comm]
    calc ∑ i ∈ I, ∑ t ∈ U.powerset, w t * (if ((H i ∩ t).card : ℝ) < N then 1 else 0)
        ≤ ∑ _i ∈ I, 10 / (81 * N) :=
          sum_le_sum fun i hi => sum_bWeight_lt_le hρ0.le hρ1 hN (hHU i hi) (hH i hi)
      _ = I.card * (10 / (81 * N)) := by rw [sum_const, nsmul_eq_mul]
  -- E[|t|] = ρ |U|
  have hEt : ∑ t ∈ U.powerset, w t * (t.card : ℝ) = ρ * U.card := by
    rw [← sum_bWeight_card_inter ρ (subset_refl U)]
    refine sum_congr rfl fun t ht => ?_
    rw [inter_eq_right.mpr (mem_powerset.mp ht)]
  -- the two bad events
  set c₁ : ℝ := 2 * ρ * U.card with hc₁
  set c₂ : ℝ := I.card / (2 * N) with hc₂
  have hc₁pos : 0 < c₁ := by positivity
  have hc₂pos : 0 < c₂ := by positivity
  have hbad₁ : ∑ t ∈ U.powerset, w t * (if c₁ < (t.card : ℝ) then 1 else 0) ≤ 1 / 2 := by
    calc ∑ t ∈ U.powerset, w t * (if c₁ < (t.card : ℝ) then 1 else 0)
        ≤ ∑ t ∈ U.powerset, w t * ((t.card : ℝ) / c₁) :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
            (ind_gt_le_div (Nat.cast_nonneg _) hc₁pos) (hw0 t)
      _ = (∑ t ∈ U.powerset, w t * (t.card : ℝ)) / c₁ := by
          rw [sum_div]; exact sum_congr rfl fun t _ => (mul_div_assoc _ _ _).symm
      _ = 1 / 2 := by
          rw [hEt, hc₁, div_eq_iff hc₁pos.ne']; ring
  have hbad₂ : ∑ t ∈ U.powerset, w t * (if c₂ < u t then 1 else 0) ≤ 20 / 81 := by
    calc ∑ t ∈ U.powerset, w t * (if c₂ < u t then 1 else 0)
        ≤ ∑ t ∈ U.powerset, w t * (u t / c₂) :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ind_gt_le_div (hu0 t) hc₂pos) (hw0 t)
      _ = (∑ t ∈ U.powerset, w t * u t) / c₂ := by
          rw [sum_div]; exact sum_congr rfl fun t _ => (mul_div_assoc _ _ _).symm
      _ ≤ (I.card * (10 / (81 * N))) / c₂ := by gcongr
      _ = 20 / 81 := by
          rw [hc₂]; field_simp; ring
  have hlt : ∑ t ∈ U.powerset, w t * ((if c₁ < (t.card : ℝ) then 1 else 0) +
      (if c₂ < u t then 1 else 0)) < ∑ t ∈ U.powerset, w t := by
    rw [sum_bWeight]
    simp_rw [mul_add]
    rw [sum_add_distrib]
    linarith
  obtain ⟨t, ht, htlt⟩ := exists_lt_of_sum_lt hlt
  have hnot₁ : ¬ c₁ < (t.card : ℝ) := by
    intro h
    rw [ite_eq_left h] at htlt
    have : w t ≤ w t * (1 + (if c₂ < u t then 1 else 0)) := by
      have : (0 : ℝ) ≤ (if c₂ < u t then 1 else 0) := ite_nonneg zero_le_one le_rfl
      nlinarith [hw0 t]
    linarith
  have hnot₂ : ¬ c₂ < u t := by
    intro h
    rw [ite_eq_left h] at htlt
    have : w t ≤ w t * ((if c₁ < (t.card : ℝ) then 1 else 0) + 1) := by
      have : (0 : ℝ) ≤ (if c₁ < (t.card : ℝ) then 1 else 0) := ite_nonneg zero_le_one le_rfl
      nlinarith [hw0 t]
    linarith
  exact ⟨t, mem_powerset.mp ht, not_lt.mp hnot₁, not_lt.mp hnot₂⟩

/-- **CPS L11 (sampling), finite-set form.** `U` a finite set, `H i ⊆ U` with
`10 N ≤ ρ |H i|` for `i ∈ U`. Some `S ⊆ U` has `|S| ≤ 2 ρ |U|`, and at most `|U| / (2N)`
elements `i ∈ U` have `|H i ∩ S| < N`. -/
theorem exists_sample {U : Finset α} (H : α → Finset α) {ρ N : ℝ} (hρ : 0 < ρ ∧ ρ ≤ 1)
    (hN : 0 < N) (hHU : ∀ i ∈ U, H i ⊆ U) (hH : ∀ i ∈ U, 10 * N ≤ ρ * (H i).card) :
    ∃ S ⊆ U, (S.card : ℝ) ≤ 2 * ρ * U.card ∧
      (((U.filter fun i => ((H i ∩ S).card : ℝ) < N).card : ℝ) ≤ U.card / (2 * N)) :=
  exists_sample₂ H hρ hN hHU hH

/-- **CPS L11, blueprint form** (`Fintype` index, `U = univ`). -/
theorem exists_sample_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (H : ι → Finset ι) {ρ N : ℝ}
    (hρ : 0 < ρ ∧ ρ ≤ 1) (hN : 0 < N) (hH : ∀ i, 10 * N ≤ ρ * (H i).card) :
    ∃ S : Finset ι, (S.card : ℝ) ≤ 2 * ρ * Fintype.card ι ∧
      (((univ.filter fun i => ((H i ∩ S).card : ℝ) < N).card : ℝ) ≤
        Fintype.card ι / (2 * N)) := by
  obtain ⟨S, -, h₁, h₂⟩ := exists_sample (U := univ) H hρ hN (fun _ _ => subset_univ _)
    (fun i _ => hH i)
  exact ⟨S, by simpa using h₁, by simpa using h₂⟩

end Erdos655.CPS
