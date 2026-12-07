module

public import Erdos655.PTS.Limit

@[expose] public section

open Filter Finset EuclideanGeometry MeasureTheory Topology
open scoped ENNReal

namespace Erdos655.PTS

/-!
# Uniform measures on finite sets (toolkit for PTS Lemma 2.6 and Corollary 1.3)

The uniform probability measure on a finite set, its disk masses, barycenters and the
normalized-measure package, finite-set geometry (centroids, diameters, separation), and a
finite-set form of Lemma 2.4.
-/

/-! ### Uniform measure on a finite set -/

/-- Uniform probability measure on a finite set `A ⊆ ℝ²`. -/
noncomputable def unifMeas (A : Finset ℝ²) : Measure ℝ² :=
  ((A.card : ℝ≥0∞)⁻¹) • ∑ x ∈ A, Measure.dirac x

lemma unifMeas_apply (A : Finset ℝ²) (E : Set ℝ²) [DecidablePred (· ∈ E)] :
    unifMeas A E = ((A.card : ℝ≥0∞)⁻¹) * ((A.filter (· ∈ E)).card : ℝ≥0∞) := by
  rw [unifMeas, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.dirac_apply, Set.indicator_apply]
  split_ifs <;> simp

lemma unifMeas_toReal (A : Finset ℝ²) (E : Set ℝ²) [DecidablePred (· ∈ E)] :
    (unifMeas A E).toReal = ((A.filter (· ∈ E)).card : ℝ) / (A.card : ℝ) := by
  rw [unifMeas_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_inv_mul]

lemma unifMeas_isProb {A : Finset ℝ²} (hA : A.Nonempty) : IsProbabilityMeasure (unifMeas A) := by
  classical
  refine ⟨?_⟩
  rw [unifMeas_apply, Finset.filter_true_of_mem (fun x _ => Set.mem_univ x)]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hA.card_pos.ne') (ENNReal.natCast_ne_top _)

lemma unifMeas_eq_zero_of_disjoint (A : Finset ℝ²) {E : Set ℝ²} (h : ∀ x ∈ A, x ∉ E) :
    unifMeas A E = 0 := by
  classical
  rw [unifMeas_apply, Finset.filter_false_of_mem h]
  simp

lemma unifMeas_compl (A : Finset ℝ²) : unifMeas A ((A : Set ℝ²)ᶜ) = 0 :=
  unifMeas_eq_zero_of_disjoint A fun _ hx hc => hc (Finset.mem_coe.mpr hx)

lemma unifMeas_pos_of_mem {A : Finset ℝ²} {E : Set ℝ²} {x : ℝ²} (hx : x ∈ A) (hxE : x ∈ E) :
    0 < unifMeas A E := by
  classical
  rw [unifMeas_apply]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) ?_
  have : 0 < (A.filter (· ∈ E)).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxE⟩⟩
  exact_mod_cast this.ne'

lemma integral_unifMeas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : Finset ℝ²) (f : ℝ² → E) :
    ∫ z, f z ∂(unifMeas A) = ((A.card : ℝ)⁻¹) • ∑ x ∈ A, f x := by
  rw [unifMeas, integral_smul_measure,
    integral_finsetSum_measure (fun x _ => integrable_dirac (by simp)), ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  simp only [integral_dirac]

lemma barycenter_unifMeas (A : Finset ℝ²) {B : Finset ℝ²} (hBA : B ⊆ A) (hB : B.Nonempty) :
    barycenter (unifMeas A) (B : Set ℝ²) = centroid B := by
  classical
  have hmeas : MeasurableSet (B : Set ℝ²) := B.finite_toSet.measurableSet
  have hfilt : A.filter (· ∈ (B : Set ℝ²)) = B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_coe]
    exact ⟨fun h => h.2, fun h => ⟨hBA h, h⟩⟩
  have hA : A.Nonempty := hB.mono hBA
  have hAc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hBc : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  unfold barycenter centroid
  rw [← integral_indicator hmeas, integral_unifMeas, unifMeas_toReal, hfilt,
    Finset.sum_indicator_subset (fun z => z) hBA, smul_smul]
  congr 1
  field_simp

/-- The uniform measure on a finite set of diameter `1` with centroid `0` is normalized. -/
noncomputable def normOfFinset (A : Finset ℝ²) (hA : A.Nonempty) (hsum : ∑ x ∈ A, x = 0)
    (hdiam : Metric.diam (A : Set ℝ²) = 1) : NormalizedMeasure where
  μ := unifMeas A
  hprob := unifMeas_isProb hA
  S := A
  hS_compact := A.finite_toSet.isCompact
  hS_ne := Finset.coe_nonempty.mpr hA
  hS_diam := hdiam
  hS_supp := unifMeas_compl A
  hS_min := fun _ hp _ hr => unifMeas_pos_of_mem hp (Metric.mem_ball_self hr)
  hbary := by rw [integral_unifMeas, hsum, smul_zero]

lemma card_filter_closedBall (A : Finset ℝ²) (p : ℝ²) (r : ℝ)
    [DecidablePred (· ∈ Metric.closedBall p r)] :
    (A.filter (· ∈ Metric.closedBall p r)).card = closedDiskCount A p r := by
  unfold closedDiskCount
  congr 1
  ext y
  simp [Metric.mem_closedBall]

lemma unifMeas_closedBall_toReal (A : Finset ℝ²) (p : ℝ²) (r : ℝ) :
    (unifMeas A (Metric.closedBall p r)).toReal = (closedDiskCount A p r : ℝ) / A.card := by
  classical
  rw [unifMeas_toReal, card_filter_closedBall]

lemma diskDiscrep_unifMeas_le (A : Finset ℝ²) {k : ℝ} (hk : 0 ≤ k)
    (hdisc : ∀ p ∈ A, ∀ q ∈ A, ∀ r ≥ 0, (closedDiskCount A p r : ℝ) - closedDiskCount A q r ≤ k) :
    diskDiscrep (unifMeas A) (A : Set ℝ²) ≤ k / A.card := by
  unfold diskDiscrep
  apply Real.sSup_le _ (div_nonneg hk (Nat.cast_nonneg _))
  rintro d ⟨p, hp, q, hq, r, hr, rfl⟩
  rw [unifMeas_closedBall_toReal, unifMeas_closedBall_toReal, ← sub_div, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [abs_le]
  constructor
  · linarith [hdisc q hq p hp r hr]
  · exact hdisc p hp q hq r hr

/-! ### Finite-set geometry -/

lemma dist_avg_le {ι : Type*} {B : Finset ι} (hB : B.Nonempty) (g : ι → ℝ²) {z : ℝ²} {r : ℝ}
    (h : ∀ p ∈ B, dist (g p) z ≤ r) : dist (((B.card : ℝ)⁻¹) • ∑ p ∈ B, g p) z ≤ r := by
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have heq : ((B.card : ℝ)⁻¹) • ∑ p ∈ B, g p - z = ((B.card : ℝ)⁻¹) • ∑ p ∈ B, (g p - z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  calc (B.card : ℝ)⁻¹ * ‖∑ p ∈ B, (g p - z)‖ ≤ (B.card : ℝ)⁻¹ * ∑ p ∈ B, ‖g p - z‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)
    _ ≤ (B.card : ℝ)⁻¹ * (B.card * r) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
        calc ∑ p ∈ B, ‖g p - z‖ ≤ ∑ _p ∈ B, r :=
              Finset.sum_le_sum fun p hp => by rw [← dist_eq_norm]; exact h p hp
          _ = B.card * r := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = r := by field_simp

lemma dist_centroid_le {B : Finset ℝ²} (hB : B.Nonempty) {z : ℝ²} {r : ℝ}
    (h : ∀ p ∈ B, dist p z ≤ r) : dist (centroid B) z ≤ r :=
  dist_avg_le hB (fun p => p) h

lemma sub_centroid_eq {B : Finset ℝ²} (hB : B.Nonempty) (p : ℝ²) :
    p - centroid B = ((B.card : ℝ)⁻¹) • ∑ p' ∈ B, (p - p') := by
  have hc : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  unfold centroid
  rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

lemma abs_inner_sub_centroid_le {B : Finset ℝ²} (hB : B.Nonempty) (p v : ℝ²) {M : ℝ}
    (h : ∀ p' ∈ B, |inner ℝ (p - p') v| ≤ M) : |inner ℝ (p - centroid B) v| ≤ M := by
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  rw [sub_centroid_eq hB, real_inner_smul_left, sum_inner, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hc.le)]
  calc (B.card : ℝ)⁻¹ * |∑ p' ∈ B, inner ℝ (p - p') v|
      ≤ (B.card : ℝ)⁻¹ * ∑ p' ∈ B, |inner ℝ (p - p') v| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hc.le)
    _ ≤ (B.card : ℝ)⁻¹ * (B.card * M) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
        calc ∑ p' ∈ B, |inner ℝ (p - p') v| ≤ ∑ _p' ∈ B, M := Finset.sum_le_sum h
          _ = B.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = M := by field_simp

lemma sum_eq_zero_iff_centroid {B : Finset ℝ²} (hB : B.Nonempty) :
    ∑ x ∈ B, x = 0 ↔ centroid B = 0 := by
  have hc : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  unfold centroid
  constructor
  · intro h; rw [h, smul_zero]
  · intro h
    have := congrArg (fun v => (B.card : ℝ) • v) h
    simpa [smul_smul, mul_inv_cancel₀ hc] using this

lemma dist_le_diam_finset {B : Finset ℝ²} {p q : ℝ²} (hp : p ∈ B) (hq : q ∈ B) :
    dist p q ≤ Metric.diam (B : Set ℝ²) :=
  Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hp hq

lemma exists_pair_diam {B : Finset ℝ²} (hB : B.Nonempty) :
    ∃ p ∈ B, ∃ q ∈ B, dist p q = Metric.diam (B : Set ℝ²) := by
  obtain ⟨x, hx, hmax⟩ := (B ×ˢ B).exists_max_image (fun x => dist x.1 x.2) (hB.product hB)
  obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
  refine ⟨x.1, hx1, x.2, hx2, le_antisymm (dist_le_diam_finset hx1 hx2) ?_⟩
  exact Metric.diam_le_of_forall_dist_le dist_nonneg fun p hp q hq =>
    hmax (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)

lemma diam_pos_of_one_lt_card {B : Finset ℝ²} (h : 1 < B.card) :
    0 < Metric.diam (B : Set ℝ²) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  exact lt_of_lt_of_le (dist_pos.mpr hab) (dist_le_diam_finset ha hb)

lemma diam_image_of_dist_eq {B : Finset ℝ²} {f : ℝ² → ℝ²} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) :
    Metric.diam ((B.image f : Finset ℝ²) : Set ℝ²) = c * Metric.diam (B : Set ℝ²) := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (mul_nonneg hc Metric.diam_nonneg)
    intro x hx y hy
    rw [Finset.coe_image] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    rw [hf]
    exact mul_le_mul_of_nonneg_left (dist_le_diam_finset hp hq) hc
  · obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair_diam hB
    rw [← hpq, ← hf]
    exact dist_le_diam_finset (Finset.mem_image_of_mem f hp) (Finset.mem_image_of_mem f hq)

lemma exists_sep (Kf : Finset ℝ²) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ a ∈ Kf, ∀ b ∈ Kf, a ≠ b → d ≤ dist a b := by
  classical
  rcases (Kf.offDiag).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun a ha b hb hab => ?_⟩
    exfalso
    have : (a, b) ∈ Kf.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
    rw [h] at this
    exact Finset.notMem_empty _ this
  · obtain ⟨x, hx, hmin⟩ := Kf.offDiag.exists_min_image (fun x => dist x.1 x.2) h
    obtain ⟨_, _, hx12⟩ := Finset.mem_offDiag.mp hx
    refine ⟨min (dist x.1 x.2) 1, lt_min (dist_pos.mpr hx12) one_pos, min_le_right _ _,
      fun a ha b hb hab => ?_⟩
    exact le_trans (min_le_left _ _) (hmin (a, b) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩))

/-- Balanced pieces: if the pieces cover `A` and their sizes differ by at most `k`,
each piece has at least `|A| / |I| - k` points. -/
lemma card_le_of_balanced {ι : Type*} [DecidableEq ι] (A : Finset ℝ²) (I : Finset ι)
    (F : ι → Finset ℝ²) {k : ℝ} (hcov : ∀ p ∈ A, ∃ i ∈ I, p ∈ F i)
    (hbal : ∀ i ∈ I, ∀ i' ∈ I, ((F i').card : ℝ) ≤ (F i).card + k)
    {i : ι} (hi : i ∈ I) : (A.card : ℝ) ≤ I.card * ((F i).card + k) := by
  classical
  have hsub : A ⊆ I.biUnion F := fun p hp => by
    obtain ⟨i', hi', hp'⟩ := hcov p hp
    exact Finset.mem_biUnion.mpr ⟨i', hi', hp'⟩
  have h1 : (A.card : ℝ) ≤ ∑ i' ∈ I, ((F i').card : ℝ) := by
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast this
  calc (A.card : ℝ) ≤ ∑ i' ∈ I, ((F i').card : ℝ) := h1
    _ ≤ ∑ _i' ∈ I, (((F i).card : ℝ) + k) := Finset.sum_le_sum fun i' hi' => hbal i hi i' hi'
    _ = I.card * ((F i).card + k) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A piece isolated at radius `ρ` around one of its points is the closed disk count. -/
lemma closedDiskCount_eq_card {A F : Finset ℝ²} (hFA : F ⊆ A) {y : ℝ²} {ρ : ℝ}
    (hin : ∀ q ∈ F, dist q y ≤ ρ) (hout : ∀ q ∈ A, q ∉ F → ρ < dist q y) :
    closedDiskCount A y ρ = F.card := by
  unfold closedDiskCount
  congr 1
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hqA, hq⟩
    by_contra hqF
    exact absurd hq (not_le.mpr (hout q hqA hqF))
  · intro hqF
    exact ⟨hFA hqF, hin q hqF⟩

lemma abs_div_sub_div_le {Np Nq xa xb k : ℝ} (hxa : 0 < xa) (hxb : 0 < xb) (hNq0 : 0 ≤ Nq)
    (hNq : Nq ≤ xb) (hN : |Np - Nq| ≤ k) (hx : |xa - xb| ≤ k) :
    |Np / xa - Nq / xb| ≤ 2 * k / xa := by
  have heq : Np / xa - Nq / xb = (Np - Nq) / xa + (Nq / xb) * ((xb - xa) / xa) := by
    field_simp
    ring
  have hq : 0 ≤ Nq / xb := div_nonneg hNq0 hxb.le
  have hq1 : Nq / xb ≤ 1 := (div_le_one hxb).mpr hNq
  rw [heq]
  calc |(Np - Nq) / xa + Nq / xb * ((xb - xa) / xa)|
      ≤ |(Np - Nq) / xa| + |Nq / xb * ((xb - xa) / xa)| := abs_add_le _ _
    _ = |Np - Nq| / xa + (Nq / xb) * (|xb - xa| / xa) := by
        rw [abs_div, abs_of_pos hxa, abs_mul, abs_of_nonneg hq, abs_div, abs_of_pos hxa]
    _ ≤ k / xa + 1 * (k / xa) := by
        apply add_le_add (div_le_div_of_nonneg_right hN hxa.le)
        apply mul_le_mul hq1 (div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact hx) hxa.le)
          (div_nonneg (abs_nonneg _) hxa.le) zero_le_one
    _ = 2 * k / xa := by ring

/-! ### Lemma 2.4 for uniform measures on finite sets -/

/-- Finite-set form of Lemma 2.4 (directional width) for the uniform measure on `A`. -/
lemma width_finset (A : Finset ℝ²) (hA : A.Nonempty) (hsum : ∑ x ∈ A, x = 0)
    (hdiam : Metric.diam (A : Set ℝ²) = 1) {k : ℝ} (hk : 0 ≤ k)
    (hdisc : ∀ p ∈ A, ∀ q ∈ A, ∀ r ≥ 0, (closedDiskCount A p r : ℝ) - closedDiskCount A q r ≤ k)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (F : ι → Finset ℝ²)
    (hF_sub : ∀ i ∈ I, F i ⊆ A) (hF_cov : ∀ p ∈ A, ∃ i ∈ I, p ∈ F i)
    (hF_ne : ∀ i ∈ I, (F i).Nonempty)
    {w s : ℝ} (hw : 0 < w) (hws : w ≤ s)
    (hF_diam : ∀ i ∈ I, Metric.diam (F i : Set ℝ²) ≤ w)
    (hF_sep : ∀ i ∈ I, ∀ i' ∈ I, F i ≠ F i' → ∀ p ∈ F i, ∀ q ∈ F i', w < dist p q)
    (J : Finset ι) (hJ : J ⊆ I)
    (hU_diam : Metric.diam ((J.biUnion F : Finset ℝ²) : Set ℝ²) ≤ s)
    (hU_sep : ∀ x ∈ J.biUnion F, ∀ z ∈ A, z ∉ J.biUnion F → 4 * s < dist x z)
    {i : ι} (hi : i ∈ J) {p p' : ℝ²} (hp : p ∈ F i) (hp' : p' ∈ F i) :
    |inner ℝ (p - p') (centroid (F i) - centroid (J.biUnion F))| ≤
      ((8 * (I.card : ℝ) + 1) * (k / A.card) / (((F i).card : ℝ) / A.card)) * s * w := by
  classical
  let M : NormalizedMeasure := normOfFinset A hA hsum hdiam
  let P : Finset (Set ℝ²) := I.image (fun i => (F i : Set ℝ²))
  let PU : Finset (Set ℝ²) := J.image (fun i => (F i : Set ℝ²))
  have hPU_sub : PU ⊆ P := Finset.image_subset_image hJ
  have hX : (F i : Set ℝ²) ∈ PU := Finset.mem_image_of_mem _ hi
  have hUeq : (⋃ Y ∈ PU, Y) = ((J.biUnion F : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp only [Set.mem_iUnion, PU, Finset.mem_image, Finset.coe_biUnion, exists_prop]
    constructor
    · rintro ⟨Y, ⟨i', hi', rfl⟩, hxY⟩
      exact ⟨i', Finset.mem_coe.mpr hi', hxY⟩
    · rintro ⟨i', hi', hx⟩
      exact ⟨_, ⟨i', hi', rfl⟩, hx⟩
  have hcov : (⋃ Y ∈ P, Y) = M.S := by
    ext x
    simp only [Set.mem_iUnion, P, Finset.mem_image, exists_prop]
    change _ ↔ x ∈ (A : Set ℝ²)
    constructor
    · rintro ⟨Y, ⟨i', hi', rfl⟩, hxY⟩
      exact Finset.mem_coe.mpr (hF_sub i' hi' hxY)
    · intro hx
      obtain ⟨i', hi', hxi⟩ := hF_cov x hx
      exact ⟨_, ⟨i', hi', rfl⟩, hxi⟩
  have hP_compact : ∀ Y ∈ P, IsCompact Y := by
    intro Y hY
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hY
    exact (F i').finite_toSet.isCompact
  have hP_ne : ∀ Y ∈ P, Y.Nonempty := by
    intro Y hY
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hY
    exact Finset.coe_nonempty.mpr (hF_ne i' hi')
  have hP_diam : ∀ Y ∈ P, Metric.diam Y ≤ w := by
    intro Y hY
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hY
    exact hF_diam i' hi'
  have hP_sep : ∀ Y₁ ∈ P, ∀ Y₂ ∈ P, Y₁ ≠ Y₂ → ∀ a ∈ Y₁, ∀ b ∈ Y₂, w < dist a b := by
    intro Y₁ hY₁ Y₂ hY₂ hne a ha b hb
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hY₁
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hY₂
    exact hF_sep i₁ hi₁ i₂ hi₂ (fun h => hne (by rw [h])) a ha b hb
  have hU_diam' : Metric.diam (⋃ Y ∈ PU, Y) ≤ s := by rw [hUeq]; exact hU_diam
  have hU_sep' : ∀ u ∈ (⋃ Y ∈ PU, Y), ∀ z ∈ M.S \ (⋃ Y ∈ PU, Y), 4 * s < dist u z := by
    rw [hUeq]
    rintro u hu z ⟨hzS, hzU⟩
    exact hU_sep u (Finset.mem_coe.mp hu) z hzS hzU
  have key := lem_PTS_2_4 M P PU hPU_sub hX hw hws hP_compact hP_ne hcov hP_diam hP_sep
    hU_diam' hU_sep' hp hp'
  rw [hUeq] at key
  have hFi_sub : F i ⊆ A := hF_sub i (hJ hi)
  have hFi_ne : (F i).Nonempty := hF_ne i (hJ hi)
  have hU_sub : J.biUnion F ⊆ A := fun x hx => by
    obtain ⟨i', hi', hx'⟩ := Finset.mem_biUnion.mp hx
    exact hF_sub i' (hJ hi') hx'
  have hU_ne : (J.biUnion F).Nonempty := by
    obtain ⟨x, hx⟩ := hFi_ne
    exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩
  have hb1 : barycenter M.μ (F i : Set ℝ²) = centroid (F i) :=
    barycenter_unifMeas A hFi_sub hFi_ne
  have hb2 : barycenter M.μ ((J.biUnion F : Finset ℝ²) : Set ℝ²) = centroid (J.biUnion F) :=
    barycenter_unifMeas A hU_sub hU_ne
  rw [hb1, hb2] at key
  refine le_trans key ?_
  have hD : diskDiscrep M.μ M.S ≤ k / A.card := diskDiscrep_unifMeas_le A hk hdisc
  have hD0 : 0 ≤ diskDiscrep M.μ M.S := by
    haveI := M.hprob
    exact diskDiscrep_nonneg M.μ M.hS_ne
  have hmass : (M.μ (F i : Set ℝ²)).toReal = ((F i).card : ℝ) / A.card := by
    have hfilt : A.filter (· ∈ (F i : Set ℝ²)) = F i := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_coe]
      exact ⟨fun h => h.2, fun h => ⟨hFi_sub h, h⟩⟩
    change (unifMeas A (F i : Set ℝ²)).toReal = _
    rw [unifMeas_toReal, hfilt]
  rw [hmass]
  have hm : (0 : ℝ) < ((F i).card : ℝ) / A.card :=
    div_pos (by exact_mod_cast hFi_ne.card_pos) (by exact_mod_cast hA.card_pos)
  have hPc : (P.card : ℝ) ≤ I.card := by exact_mod_cast Finset.card_image_le
  have hs0 : 0 ≤ s := hw.le.trans hws
  have h1 : (8 * (P.card : ℝ) + 1) * diskDiscrep M.μ M.S ≤ (8 * (I.card : ℝ) + 1) * (k / A.card) :=
    mul_le_mul (by linarith) hD hD0 (by positivity)
  have h2 := div_le_div_of_nonneg_right h1 hm.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hs0) hw.le

end Erdos655.PTS
