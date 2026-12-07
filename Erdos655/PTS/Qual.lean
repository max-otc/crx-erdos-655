module

public import Erdos655.PTS.Scale

@[expose] public section

open Filter Finset EuclideanGeometry MeasureTheory Topology
open scoped ENNReal

namespace Erdos655.PTS

/-!
# Pham–Tran–Shen (arXiv:2612.00068v1) — Lemma 2.6 for uniform measures on finite sets

`qual_finite`: if `A_j` are finite sets with centroid `0`, diameter `1`, `|A_j| → ∞` and closed
disk-count discrepancy `≤ κ_j |A_j|` with `κ_j → 0`, then along a subsequence `A_j → C_{1/2}` in
Hausdorff distance and the uniform measures converge weakly to `σ_{1/2}`.
Finite limits are excluded by the two-scale argument (`finite_limit_false`).
-/

lemma ev_lt_of_tendsto {f : ℕ → ℝ} {v : ℝ} (hf : Tendsto f atTop (𝓝 v)) {c : ℝ} (hc : v < c) :
    ∀ᶠ j in atTop, f j < c :=
  (hf.eventually (Iio_mem_nhds hc)).mono fun _ h => h

lemma subset_pair_of_circle_perp {K : Set ℝ²} {a : ℝ²} {R : ℝ} (ha : a ≠ 0) (hR : 0 ≤ R)
    (hK_circle : ∀ v ∈ K, ‖v‖ = R) (hK_perp : ∀ v ∈ K, inner ℝ v a = 0) :
    ∃ z : ℝ², inner ℝ z a = 0 ∧ K ⊆ {z, -z} := by
  let u : ℝ² := (‖a‖⁻¹) • c2e (Complex.I * e2c a)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)), norm_c2e, norm_mul,
      Complex.norm_I, one_mul, norm_e2c, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hu_perp : inner ℝ u a = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [u, e2c, c2e]; ring
  refine ⟨R • u, by rw [real_inner_smul_left, hu_perp, mul_zero], ?_⟩
  intro v hv
  have hvC : ‖v‖ = R := hK_circle v hv
  have hv_perp : inner ℝ v a = 0 := hK_perp v hv
  set c := inner ℝ v u
  have hveq : v = c • u := by
    have hdiff_a : inner ℝ (v - c • u) a = 0 := by
      rw [inner_sub_left, inner_smul_left, hv_perp, hu_perp]; simp
    have hdiff_u : inner ℝ (v - c • u) u = 0 := by
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]; simp [c]
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hua : inner ℝ a u = 0 := by rw [real_inner_comm]; exact hu_perp
    exact sub_eq_zero.mp (eq_zero_of_orthogonal_basis_R2 ha hu_ne hua hdiff_a hdiff_u)
  have hc_abs : |c| = R := by
    have := congrArg norm hveq
    rw [hvC, norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at this
    exact this.symm
  rcases abs_eq hR |>.mp hc_abs with rfl | hneg
  · exact Or.inl hveq
  · right; rw [hveq, hneg, neg_smul]; exact Set.mem_singleton _

lemma pair_of_two_points {K : Set ℝ²} {v x y : ℝ²} (hsub : K ⊆ {v, -v}) (hx : x ∈ K)
    (hy : y ∈ K) (hxy : x ≠ y) : v ≠ -v ∧ v ∈ K ∧ -v ∈ K := by
  have hx' := hsub hx
  have hy' := hsub hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' hy'
  rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2
  · exact absurd (h1.trans h2.symm) hxy
  · exact ⟨fun h => hxy (by rw [h1, h2, ← h]), h1 ▸ hx, h2 ▸ hy⟩
  · exact ⟨fun h => hxy (by rw [h1, h2, ← h]), h2 ▸ hy, h1 ▸ hx⟩
  · exact absurd (h1.trans h2.symm) hxy

/-- Final contradiction of the two-scale argument. -/
theorem second_scale_false (A : ℕ → Finset ℝ²) (hA_ne : ∀ j, (A j).Nonempty)
    (hA_sum : ∀ j, ∑ x ∈ A j, x = 0) (hA_diam : ∀ j, Metric.diam (A j : Set ℝ²) = 1)
    (κ : ℕ → ℝ) (hκ0 : ∀ j, 0 ≤ κ j) (hκ : Tendsto κ atTop (𝓝 0))
    (hdisc : ∀ j, ∀ p ∈ A j, ∀ q ∈ A j, ∀ r ≥ 0,
      (closedDiskCount (A j) p r : ℝ) - closedDiskCount (A j) q r ≤ κ j * (A j).card)
    (hcard : Tendsto (fun j => ((A j).card : ℝ)) atTop atTop)
    (Kf : Finset ℝ²) (hKf : Kf.Nonempty) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hsep : ∀ a ∈ Kf, ∀ b ∈ Kf, a ≠ b → d ≤ dist a b)
    (hH : TendstoHausdorff (fun j => (A j : Set ℝ²)) (Kf : Set ℝ²))
    (hK0 : ∀ a ∈ Kf, a ≠ 0)
    (z : ℝ² → ℝ²) (hz0 : ∀ a ∈ Kf, z a ≠ 0) (hz1 : ∀ a ∈ Kf, ‖z a‖ ≤ 1)
    (hzp : ∀ a ∈ Kf, inner ℝ a (z a) = 0)
    (hT : ∀ η > 0, ∀ᶠ j in atTop, ∀ a ∈ Kf, ∀ p ∈ clu (A j) d a,
      dist ((cluScale (A j) d Kf)⁻¹ • (p - centroid (clu (A j) d a))) (z a) < η ∨
      dist ((cluScale (A j) d Kf)⁻¹ • (p - centroid (clu (A j) d a))) (-z a) < η)
    (hT2 : ∀ η > 0, ∀ᶠ j in atTop, ∀ a ∈ Kf,
      (∃ p ∈ clu (A j) d a,
        dist ((cluScale (A j) d Kf)⁻¹ • (p - centroid (clu (A j) d a))) (z a) < η) ∧
      (∃ p ∈ clu (A j) d a,
        dist ((cluScale (A j) d Kf)⁻¹ • (p - centroid (clu (A j) d a))) (-z a) < η)) :
    False := by
  classical
  have hm1 : (1 : ℝ) ≤ Kf.card := by exact_mod_cast Finset.card_pos.mpr hKf
  have hm0 : (0 : ℝ) < Kf.card := by linarith
  obtain ⟨aζ, haζ, hζmin⟩ := Kf.exists_min_image (fun a => ‖z a‖) hKf
  obtain ⟨aα, haα, hαmin⟩ := Kf.exists_min_image (fun a => ‖a‖) hKf
  have hζ : 0 < ‖z aζ‖ := norm_pos_iff.mpr (hz0 aζ haζ)
  have hα : 0 < ‖aα‖ := norm_pos_iff.mpr (hK0 aα haα)
  set ζ : ℝ := ‖z aζ‖ with hζ_def
  set α : ℝ := ‖aα‖ with hα_def
  set B : ℝ := 1 / α + 1 / ζ with hB_def
  have hB : 0 < B := by positivity
  set C : ℝ := 4 * Kf.card * (16 * Kf.card + 1) with hC_def
  have hC : 0 < C := by positivity
  set ε₀ : ℝ := 1 / (16 * Kf.card * B) with hε₀_def
  have hε₀ : 0 < ε₀ := by positivity
  set η : ℝ := min (min (d / (13 * Kf.card)) (ζ / (4 * Kf.card))) ε₀ with hη_def
  have hη1 : η ≤ d / (13 * Kf.card) := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ ζ / (4 * Kf.card) := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ ε₀ := min_le_right _ _
  have hη : 0 < η := lt_min (lt_min (div_pos hd (by linarith)) (div_pos hζ (by linarith))) hε₀
  have hη6 : η ≤ d / 6 :=
    hη1.trans (div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith))
  have ev1 := clu_facts hH hsep hη hη6
  have ev2 := hT η hη
  have ev3 := hT2 η hη
  have ev4 : ∀ᶠ j in atTop, κ j < 1 / (4 * Kf.card) :=
    ev_lt_of_tendsto hκ (div_pos one_pos (by linarith))
  have ev5 : ∀ᶠ j in atTop, C * κ j < ε₀ := by
    have : Tendsto (fun j => C * κ j) atTop (𝓝 0) := by simpa using hκ.const_mul C
    exact ev_lt_of_tendsto this hε₀
  have ev6 : ∀ᶠ j in atTop, 8 * (Kf.card : ℝ) ≤ (A j).card :=
    hcard.eventually (eventually_ge_atTop _)
  obtain ⟨j, h1, h2, h3, h4, h5, h6⟩ :=
    (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and ev6))))).exists
  obtain ⟨a, ha, e, he1, _, hea, hez⟩ := second_scale_step (hA_ne j) (hA_sum j) (hA_diam j)
    (hκ0 j) (hdisc j) hKf hd hd1 hsep hz1 hζ (fun a ha => hζmin a ha) hη hη1 hη2 h4.le h6
    h1.1 h1.2.1 h2 h3
  have hnorm := norm_le_of_orth (hK0 a ha) (hz0 a ha) (hzp a ha) e
  have hbound : C * κ j + η ≤ 2 * ε₀ := by linarith
  have hb0 : 0 ≤ C * κ j + η := by have := mul_nonneg hC.le (hκ0 j); linarith
  have hq1 : |inner ℝ e a| / ‖a‖ ≤ (C * κ j + η) / α :=
    (div_le_div_of_nonneg_right hea (norm_nonneg a)).trans
      (div_le_div_of_nonneg_left hb0 hα (hαmin a ha))
  have hq2 : |inner ℝ e (z a)| / ‖z a‖ ≤ (C * κ j + η) / ζ :=
    (div_le_div_of_nonneg_right hez (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hb0 hζ (hζmin a ha))
  have hsumq : (C * κ j + η) / α + (C * κ j + η) / ζ = (C * κ j + η) * B := by
    rw [hB_def]; ring
  have hfin : (C * κ j + η) * B ≤ 1 / (8 * Kf.card) := by
    calc (C * κ j + η) * B ≤ (2 * ε₀) * B := mul_le_mul_of_nonneg_right hbound hB.le
      _ = 1 / (8 * Kf.card) := by rw [hε₀_def]; field_simp; ring
  have hlt : 1 / (8 * (Kf.card : ℝ)) < 1 / (2 * Kf.card) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  linarith

/-- Finite-limit exclusion, after the shift that makes every index good. -/
theorem finite_limit_inner (A : ℕ → Finset ℝ²) (hA_ne : ∀ j, (A j).Nonempty)
    (hA_sum : ∀ j, ∑ x ∈ A j, x = 0) (hA_diam : ∀ j, Metric.diam (A j : Set ℝ²) = 1)
    (κ : ℕ → ℝ) (hκ0 : ∀ j, 0 ≤ κ j) (hκ : Tendsto κ atTop (𝓝 0))
    (hdisc : ∀ j, ∀ p ∈ A j, ∀ q ∈ A j, ∀ r ≥ 0,
      (closedDiskCount (A j) p r : ℝ) - closedDiskCount (A j) q r ≤ κ j * (A j).card)
    (hcard : Tendsto (fun j => ((A j).card : ℝ)) atTop atTop)
    (Kf : Finset ℝ²) (hKf : Kf.Nonempty)
    (hH : TendstoHausdorff (fun j => (A j : Set ℝ²)) (Kf : Set ℝ²))
    (hK0 : ∀ a ∈ Kf, a ≠ 0) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hsep : ∀ a ∈ Kf, ∀ b ∈ Kf, a ≠ b → d ≤ dist a b)
    (hgood : ∀ j, (∀ p ∈ A j, ∃ a ∈ Kf, p ∈ clu (A j) d a) ∧
      (∀ a ∈ Kf, ∀ p ∈ clu (A j) d a, dist p a < d / (6 * Kf.card)) ∧
      (∀ a ∈ Kf, (clu (A j) d a).Nonempty) ∧ κ j ≤ 1 / (4 * Kf.card) ∧
      8 * (Kf.card : ℝ) ≤ (A j).card) :
    False := by
  classical
  have hm1 : (1 : ℝ) ≤ Kf.card := by exact_mod_cast Finset.card_pos.mpr hKf
  have hm0 : (0 : ℝ) < Kf.card := by linarith
  have hη₀ : 0 < d / (6 * Kf.card) := div_pos hd (by linarith)
  have hη₀6 : d / (6 * Kf.card) ≤ d / 6 := div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
  have hcov := fun j => (hgood j).1
  have hrad := fun j => (hgood j).2.1
  have hne := fun j => (hgood j).2.2.1
  have hn0 : ∀ j, (0 : ℝ) < (A j).card := fun j => by exact_mod_cast (hA_ne j).card_pos
  have hmκ : ∀ j, (Kf.card : ℝ) * κ j ≤ 1 / 4 := fun j => by
    have := (hgood j).2.2.2.1
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hcl := fun j => clu_card_lower hd (hdisc j) hsep (hcov j) (hrad j) hη₀ hη₀6 (hne j)
  have hlow : ∀ j, ∀ a ∈ Kf, 3 / 4 * ((A j).card / (Kf.card : ℝ)) ≤ ((clu (A j) d a).card : ℝ) := by
    intro j a ha
    have h1 := (hcl j).2 a ha
    have h2 : (Kf.card : ℝ) * (κ j * (A j).card) ≤ (A j).card / 4 := by
      have := mul_le_mul_of_nonneg_right (hmκ j) (hn0 j).le
      linarith
    have h3 : 3 / 4 * ((A j).card / (Kf.card : ℝ)) = (3 / 4 * (A j).card) / Kf.card := by ring
    rw [h3, div_le_iff₀ hm0]
    linarith
  have hbig : ∀ j, ∀ a ∈ Kf, 1 < (clu (A j) d a).card := by
    intro j a ha
    have h1 := hlow j a ha
    have h3 : (8 : ℝ) ≤ (A j).card / (Kf.card : ℝ) := by
      rw [le_div_iff₀ hm0]; linarith [(hgood j).2.2.2.2]
    have h2 : (6 : ℝ) ≤ 3 / 4 * ((A j).card / (Kf.card : ℝ)) := by linarith
    exact_mod_cast (show (1 : ℝ) < (clu (A j) d a).card by linarith)
  obtain ⟨a₁, ha₁⟩ := hKf
  have hu : ∀ j, 0 < cluScale (A j) d Kf := fun j => cluScale_pos ha₁ (hbig j a₁ ha₁)
  have hu_le : ∀ j, cluScale (A j) d Kf ≤ d / 3 := fun j => by
    have h1 := cluScale_le (d := d) (hrad j) hη₀
    have h2 : (Kf.card : ℝ) * (2 * (d / (6 * Kf.card))) = d / 3 := by field_simp; ring
    linarith
  have hdu : ∀ j, ∀ a ∈ Kf, Metric.diam (clu (A j) d a : Set ℝ²) ≤ cluScale (A j) d Kf :=
    fun j a ha => diam_clu_le_scale (A j) Kf d ha
  have hcsep : ∀ j, ∀ a ∈ Kf, ∀ b ∈ Kf, a ≠ b → ∀ p ∈ clu (A j) d a, ∀ q ∈ clu (A j) d b,
      cluScale (A j) d Kf < dist p q := by
    intro j a ha b hb hab p hp q hq
    have := clu_sep hsep (hrad j) hη₀6 ha hb hab hp hq
    linarith [hu_le j]
  -- rescaled clusters
  have hT_sub : ∀ a ∈ Kf, ∀ j,
      (resc (clu (A j) d a) (cluScale (A j) d Kf) : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1 :=
    fun a ha j => resc_subset_closedBall (hne j a ha) (hu j) (hdu j a ha)
  have hT_prob : ∀ a ∈ Kf, ∀ j,
      IsProbabilityMeasure (unifMeas (resc (clu (A j) d a) (cluScale (A j) d Kf))) :=
    fun a ha j => unifMeas_isProb (resc_nonempty (hne j a ha) _)
  have hT_supp : ∀ a ∈ Kf, ∀ j,
      unifMeas (resc (clu (A j) d a) (cluScale (A j) d Kf)) (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0 :=
    fun a ha j => measure_mono_null (Set.compl_subset_compl.mpr (hT_sub a ha j)) (unifMeas_compl _)
  obtain ⟨φ, K', η', hφ, hlim⟩ := exists_common_subseq_limits Kf
    (fun a j => (resc (clu (A j) d a) (cluScale (A j) d Kf) : Set ℝ²))
    (fun a j => unifMeas (resc (clu (A j) d a) (cluScale (A j) d Kf)))
    (fun a _ j => (resc (clu (A j) d a) (cluScale (A j) d Kf)).finite_toSet.isCompact)
    (fun a ha j => Finset.coe_nonempty.mpr (resc_nonempty (hne j a ha) _))
    hT_sub hT_prob hT_supp
  -- (a) equal closed-ball masses across all limits
  have heq : ∀ a ∈ Kf, ∀ b ∈ Kf, ∀ x ∈ K' a, ∀ y ∈ K' b, ∀ r ≥ 0,
      ((η' a : Measure ℝ²) (Metric.closedBall x r)).toReal =
        ((η' b : Measure ℝ²) (Metric.closedBall y r)).toReal := by
    intro a ha b hb x hx y hy r hr
    obtain ⟨_, _, _, hsa, hHa, hWa⟩ := hlim a ha
    obtain ⟨_, _, _, hsb, hHb, hWb⟩ := hlim b hb
    have hδ : Tendsto (fun j => 8 / 3 * (Kf.card : ℝ) * κ (φ j)) atTop (𝓝 0) := by
      simpa using (hκ.comp hφ.tendsto_atTop).const_mul (8 / 3 * (Kf.card : ℝ))
    refine eq_closedBall_measure_of_two_limits (fun j => hT_prob a ha (φ j))
      (fun j => hT_prob b hb (φ j)) (fun j => hT_supp a ha (φ j)) (fun j => hT_supp b hb (φ j))
      hsa hsb hHa hHb hWa hWb hδ (Eventually.of_forall fun j => ?_) hx hy hr
    intro p hp q hq r' hr'
    have hL : 0 < 3 / 4 * ((A (φ j)).card / (Kf.card : ℝ)) := by
      have := hn0 (φ j); positivity
    refine le_of_le_of_eq (resc_cross (hu _) hL (hdisc _) (hcov _) (hcsep _) (hdu _)
      (hcl _).1 (hlow _) ha hb hp hq hr') ?_
    have := (hn0 (φ j)).ne'
    field_simp
    ring
  -- (b) barycenters, (c) supports, (d) circles
  have hbary : ∀ a ∈ Kf, ∫ x, x ∂(η' a : Measure ℝ²) = 0 := by
    intro a ha
    obtain ⟨_, _, _, hsa, _, hWa⟩ := hlim a ha
    exact barycenter_eq_zero_of_weak_limit (fun j => hT_prob a ha (φ j))
      (fun j => hT_supp a ha (φ j))
      (fun j => by rw [integral_unifMeas, sum_resc (hne _ a ha) (hu _), smul_zero]) hsa hWa
  have hsuppK : ∀ a ∈ Kf, (η' a : Measure ℝ²) (K' a)ᶜ = 0 := by
    intro a ha
    obtain ⟨hKc, _, _, _, hHa, hWa⟩ := hlim a ha
    exact supp_subset_of_tendstoHausdorff (fun j => hT_prob a ha (φ j))
      (fun j => unifMeas_compl _) hKc.isClosed hHa hWa
  have hcirc : ∀ a ∈ Kf, ∃ R ≥ 0, ∀ p ∈ K' a, ‖p‖ = R := by
    intro a ha
    obtain ⟨hKc, hKne, _, _, _, _⟩ := hlim a ha
    exact norm_const_of_eq_closedBall hKc hKne (hsuppK a ha) (hbary a ha) (heq a ha a ha)
  -- (e) the limits are orthogonal to `a`
  have hfw : ∀ j, ∀ a ∈ Kf, ∀ p ∈ clu (A j) d a,
      |inner ℝ ((cluScale (A j) d Kf)⁻¹ • (p - centroid (clu (A j) d a)))
        (centroid (clu (A j) d a))| ≤ 2 * Kf.card * (8 * Kf.card + 1) * κ j := by
    intro j a ha p hp
    have hk : 0 ≤ κ j * (A j).card := mul_nonneg (hκ0 j) (hn0 j).le
    have hconst : (8 * (Kf.card : ℝ) + 1) * (κ j * (A j).card / (A j).card) /
        (((clu (A j) d a).card : ℝ) / (A j).card) ≤ 2 * Kf.card * (8 * Kf.card + 1) * κ j := by
      have hκn : κ j * (A j).card / (A j).card = κ j := by field_simp [(hn0 j).ne']
      have hXn : 3 / 4 / (Kf.card : ℝ) ≤ ((clu (A j) d a).card : ℝ) / (A j).card := by
        rw [le_div_iff₀ (hn0 j)]
        have := hlow j a ha
        calc 3 / 4 / (Kf.card : ℝ) * (A j).card = 3 / 4 * ((A j).card / (Kf.card : ℝ)) := by ring
          _ ≤ _ := this
      have hXpos : 0 < 3 / 4 / (Kf.card : ℝ) := by positivity
      rw [hκn, div_le_iff₀ (hXpos.trans_le hXn)]
      calc (8 * (Kf.card : ℝ) + 1) * κ j
          ≤ 2 * Kf.card * (8 * Kf.card + 1) * κ j * (3 / 4 / (Kf.card : ℝ)) := by
            have : 2 * (Kf.card : ℝ) * (8 * Kf.card + 1) * κ j * (3 / 4 / (Kf.card : ℝ)) =
                3 / 2 * ((8 * Kf.card + 1) * κ j) := by field_simp; ring
            rw [this]
            have : 0 ≤ (8 * (Kf.card : ℝ) + 1) * κ j := mul_nonneg (by positivity) (hκ0 j)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hXn (by have := hκ0 j; positivity)
    have hw := fun p' (hp' : p' ∈ clu (A j) d a) =>
      (first_width (hA_ne j) (hA_sum j) (hA_diam j) hk (hdisc j) hd hd1 hsep (hcov j) hη₀ le_rfl
        (hrad j) (hne j) (hu j) ha hp hp').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst zero_le_one) (hu j).le)
    have havg := abs_inner_sub_centroid_le (hne j a ha) p (centroid (clu (A j) d a))
      (M := 2 * Kf.card * (8 * Kf.card + 1) * κ j * 1 * cluScale (A j) d Kf) hw
    rw [real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hu j).le),
      inv_mul_le_iff₀ (hu j)]
    linarith
  have hperp : ∀ a ∈ Kf, ∀ x ∈ K' a, inner ℝ x a = 0 := by
    intro a ha x hx
    obtain ⟨_, _, _, _, hHa, _⟩ := hlim a ha
    by_contra hne0
    have hε : 0 < |inner ℝ x a| := abs_pos.mpr hne0
    set ε := |inner ℝ x a| with hε_def
    set η₁ : ℝ := min (d / (6 * Kf.card)) (ε / (4 * (‖a‖ + 1))) with hη₁_def
    have hη₁ : 0 < η₁ := lt_min hη₀ (div_pos hε (by positivity))
    have hη₁6 : η₁ ≤ d / 6 := (min_le_left _ _).trans hη₀6
    have hη₁ε : η₁ * (‖a‖ + 1) ≤ ε / 4 := by
      have := min_le_right (d / (6 * Kf.card)) (ε / (4 * (‖a‖ + 1)))
      rw [← hη₁_def, le_div_iff₀ (by positivity)] at this
      linarith
    have E1 : ∀ᶠ j in atTop, ∃ x' ∈ (resc (clu (A (φ j)) d a) (cluScale (A (φ j)) d Kf) : Set ℝ²),
        dist x' x < η₁ := (hHa η₁ hη₁).mono fun j hj => hj.2 x hx
    have E2 : ∀ᶠ j in atTop, ∀ p ∈ clu (A (φ j)) d a, dist p a < η₁ :=
      (hφ.tendsto_atTop.eventually (clu_facts hH hsep hη₁ hη₁6)).mono fun j hj => hj.2.1 a ha
    have E3 : ∀ᶠ j in atTop, 2 * Kf.card * (8 * Kf.card + 1) * κ (φ j) < ε / 4 := by
      have : Tendsto (fun j => 2 * Kf.card * (8 * Kf.card + 1) * κ (φ j)) atTop (𝓝 0) := by
        simpa using (hκ.comp hφ.tendsto_atTop).const_mul (2 * (Kf.card : ℝ) * (8 * Kf.card + 1))
      exact ev_lt_of_tendsto this (by positivity)
    obtain ⟨j, hj1, hj2, hj3⟩ := (E1.and (E2.and E3)).exists
    obtain ⟨x', hx', hdx⟩ := hj1
    obtain ⟨p, hp, rfl⟩ := mem_resc (Finset.mem_coe.mp hx')
    set c := centroid (clu (A (φ j)) d a)
    have hb1 := hfw (φ j) a ha p hp
    have hb2 : dist c a ≤ η₁ :=
      dist_centroid_le (hne _ a ha) fun q hq => (hj2 q hq).le
    have hb3 : ‖(cluScale (A (φ j)) d Kf)⁻¹ • (p - c)‖ ≤ 1 :=
      norm_resc_le (hne _ a ha) (hu _) (hdu _ a ha) hp
    set x' := (cluScale (A (φ j)) d Kf)⁻¹ • (p - c)
    have hsplit : inner ℝ x a = inner ℝ (x - x') a + inner ℝ x' (a - c) + inner ℝ x' c := by
      rw [inner_sub_left, inner_sub_right]; ring
    have i1 : |inner ℝ (x - x') a| ≤ η₁ * ‖a‖ := by
      have := abs_real_inner_le_norm (x - x') a
      rw [← dist_eq_norm, dist_comm] at this
      exact this.trans (mul_le_mul_of_nonneg_right hdx.le (norm_nonneg a))
    have i2 : |inner ℝ x' (a - c)| ≤ η₁ := by
      have := abs_real_inner_le_norm x' (a - c)
      rw [← dist_eq_norm, dist_comm] at this
      calc _ ≤ ‖x'‖ * dist c a := this
        _ ≤ 1 * η₁ := mul_le_mul hb3 hb2 dist_nonneg zero_le_one
        _ = η₁ := one_mul _
    have i3 := abs_add_le (inner ℝ (x - x') a + inner ℝ x' (a - c)) (inner ℝ x' c)
    have i4 := abs_add_le (inner ℝ (x - x') a) (inner ℝ x' (a - c))
    rw [← hsplit] at i3
    have : ε ≤ ε / 4 + ε / 4 := by
      rw [hε_def]
      linarith
    linarith
  -- (f) one limit has positive diameter
  have hsum1 : ∀ j, ∑ a ∈ Kf,
      Metric.diam (resc (clu (A j) d a) (cluScale (A j) d Kf) : Set ℝ²) = 1 := by
    intro j
    rw [Finset.sum_congr rfl (fun a _ => diam_resc (hu j)), ← Finset.mul_sum]
    exact inv_mul_cancel₀ (hu j).ne'
  have hsumK : ∑ a ∈ Kf, Metric.diam (K' a) = 1 := by
    have hl : Tendsto (fun k => ∑ a ∈ Kf,
        Metric.diam (resc (clu (A (φ k)) d a) (cluScale (A (φ k)) d Kf) : Set ℝ²)) atTop
        (𝓝 (∑ a ∈ Kf, Metric.diam (K' a))) :=
      tendsto_finsetSum _ fun a ha =>
        tendsto_diam_of_tendstoHausdorff (fun j => Finset.finite_toSet _ |>.isBounded)
          (hlim a ha).1.isBounded (hlim a ha).2.2.2.2.1
    have hc : (fun k => ∑ a ∈ Kf,
        Metric.diam (resc (clu (A (φ k)) d a) (cluScale (A (φ k)) d Kf) : Set ℝ²)) = fun _ => 1 :=
      funext fun k => hsum1 (φ k)
    rw [hc] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  obtain ⟨a₀, ha₀, hdiam₀⟩ : ∃ a ∈ Kf, 1 / (Kf.card : ℝ) ≤ Metric.diam (K' a) := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.sum_lt_sum_of_nonempty ⟨a₁, ha₁⟩ hcon
    have h2 : ∑ _a ∈ Kf, 1 / (Kf.card : ℝ) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]; field_simp
    linarith
  -- (g) every limit is a nondegenerate antipodal pair orthogonal to `a`
  have hpair : ∀ a ∈ Kf, ∃ v : ℝ², inner ℝ v a = 0 ∧ K' a ⊆ {v, -v} := by
    intro a ha
    obtain ⟨R, hR, hRK⟩ := hcirc a ha
    exact subset_pair_of_circle_perp (hK0 a ha) hR hRK (hperp a ha)
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ : ∃ x ∈ K' a₀, ∃ y ∈ K' a₀, x ≠ y := by
    by_contra hcon
    push Not at hcon
    have h1 : Metric.diam (K' a₀) ≤ 0 := Metric.diam_le_of_forall_dist_le le_rfl
      fun x hx y hy => by rw [hcon x hx y hy, dist_self]
    have h2 : 0 < 1 / (Kf.card : ℝ) := div_pos one_pos hm0
    linarith
  obtain ⟨v₀, _, hv₀sub⟩ := hpair a₀ ha₀
  obtain ⟨hv₀ne, hv₀K, hv₀Kn⟩ := pair_of_two_points hv₀sub hx₀ hy₀ hxy₀
  have hhalf₀ : ((η' a₀ : Measure ℝ²) {v₀}).toReal ≤ 1 / 2 := by
    have heq0 := heq a₀ ha₀ a₀ ha₀ v₀ hv₀K (-v₀) hv₀Kn 0 le_rfl
    rw [Metric.closedBall_zero, Metric.closedBall_zero] at heq0
    have hdisj : Disjoint ({v₀} : Set ℝ²) {-v₀} := Set.disjoint_singleton.mpr hv₀ne
    have hU := measure_union (μ := (η' a₀ : Measure ℝ²)) hdisj (measurableSet_singleton (-v₀))
    have hle : (η' a₀ : Measure ℝ²) ({v₀} ∪ {-v₀}) ≤ 1 := prob_le_one
    rw [hU] at hle
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
    linarith
  have hz : ∀ a ∈ Kf, ∃ v : ℝ², v ≠ 0 ∧ inner ℝ a v = 0 ∧ v ∈ K' a ∧ -v ∈ K' a ∧
      K' a ⊆ {v, -v} := by
    intro a ha
    obtain ⟨v, hva, hsub⟩ := hpair a ha
    obtain ⟨x, hx⟩ := (hlim a ha).2.1
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ K' a, y ≠ x := by
      by_contra hcon
      push Not at hcon
      have h1 : (η' a : Measure ℝ²) {x} = 1 := by
        apply le_antisymm prob_le_one
        calc (1 : ℝ≥0∞) = (η' a : Measure ℝ²) Set.univ := measure_univ.symm
          _ ≤ (η' a : Measure ℝ²) ((K' a)ᶜ ∪ {x}) := measure_mono fun y _ => by
              by_cases hy : y ∈ K' a
              · exact Or.inr (hcon y hy)
              · exact Or.inl hy
          _ ≤ (η' a : Measure ℝ²) (K' a)ᶜ + (η' a : Measure ℝ²) {x} := measure_union_le _ _
          _ = (η' a : Measure ℝ²) {x} := by rw [hsuppK a ha, zero_add]
      have heqx := heq a ha a₀ ha₀ x hx v₀ hv₀K 0 le_rfl
      rw [Metric.closedBall_zero, Metric.closedBall_zero, h1, ENNReal.toReal_one] at heqx
      linarith
    obtain ⟨hvv, hvK, hvnK⟩ := pair_of_two_points hsub hy hx hxy
    exact ⟨v, fun h => hvv (by rw [h, neg_zero]), by rw [real_inner_comm]; exact hva, hvK, hvnK,
      hsub⟩
  choose! z hz using hz
  have hz1 : ∀ a ∈ Kf, ‖z a‖ ≤ 1 := fun a ha => by
    have := (hlim a ha).2.2.1 (hz a ha).2.2.1
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  -- (h) the second scale along the subsequence
  refine second_scale_false (fun j => A (φ j)) (fun j => hA_ne _) (fun j => hA_sum _)
    (fun j => hA_diam _) (fun j => κ (φ j)) (fun j => hκ0 _) (hκ.comp hφ.tendsto_atTop)
    (fun j => hdisc _) (hcard.comp hφ.tendsto_atTop) Kf ⟨a₁, ha₁⟩ hd hd1 hsep
    (fun η hη => hφ.tendsto_atTop.eventually (hH η hη)) hK0 z (fun a ha => (hz a ha).1) hz1
    (fun a ha => (hz a ha).2.1) ?_ ?_
  · intro η hη
    refine (Filter.eventually_all_finset Kf).mpr fun a ha => ?_
    obtain ⟨_, _, _, _, hHa, _⟩ := hlim a ha
    refine (hHa η hη).mono fun j hj => fun p hp => ?_
    obtain ⟨q, hq, hdq⟩ := hj.1 _ (Finset.mem_coe.mpr (resc_mem _ hp))
    rcases (hz a ha).2.2.2.2 hq with hq' | hq'
    · left; rw [← hq']; exact hdq
    · right; rw [Set.mem_singleton_iff.mp hq'] at hdq; exact hdq
  · intro η hη
    refine (Filter.eventually_all_finset Kf).mpr fun a ha => ?_
    obtain ⟨_, _, _, _, hHa, _⟩ := hlim a ha
    refine (hHa η hη).mono fun j hj => ⟨?_, ?_⟩
    · obtain ⟨x', hx', hdx⟩ := hj.2 (z a) (hz a ha).2.2.1
      obtain ⟨p, hp, rfl⟩ := mem_resc (Finset.mem_coe.mp hx')
      exact ⟨p, hp, hdx⟩
    · obtain ⟨x', hx', hdx⟩ := hj.2 (-z a) (hz a ha).2.2.2.1
      obtain ⟨p, hp, rfl⟩ := mem_resc (Finset.mem_coe.mp hx')
      exact ⟨p, hp, hdx⟩

/-- Finite limits of the supports are impossible (PTS Lemma 2.6, two-scale argument). -/
theorem finite_limit_false (A : ℕ → Finset ℝ²) (hA_ne : ∀ j, (A j).Nonempty)
    (hA_sum : ∀ j, ∑ x ∈ A j, x = 0) (hA_diam : ∀ j, Metric.diam (A j : Set ℝ²) = 1)
    (κ : ℕ → ℝ) (hκ0 : ∀ j, 0 ≤ κ j) (hκ : Tendsto κ atTop (𝓝 0))
    (hdisc : ∀ j, ∀ p ∈ A j, ∀ q ∈ A j, ∀ r ≥ 0,
      (closedDiskCount (A j) p r : ℝ) - closedDiskCount (A j) q r ≤ κ j * (A j).card)
    (hcard : Tendsto (fun j => ((A j).card : ℝ)) atTop atTop)
    (Kf : Finset ℝ²) (hH : TendstoHausdorff (fun j => (A j : Set ℝ²)) (Kf : Set ℝ²))
    (hK0 : ∀ a ∈ Kf, a ≠ 0) : False := by
  classical
  have hKf : Kf.Nonempty := by
    obtain ⟨j, hj⟩ := (hH 1 one_pos).exists
    obtain ⟨p, hp⟩ := hA_ne j
    obtain ⟨q, hq, _⟩ := hj.1 p hp
    exact ⟨q, hq⟩
  obtain ⟨d, hd, hd1, hsep⟩ := exists_sep Kf
  have hm1 : (1 : ℝ) ≤ Kf.card := by exact_mod_cast Finset.card_pos.mpr hKf
  have hη₀ : 0 < d / (6 * Kf.card) := div_pos hd (by linarith)
  have hη₀6 : d / (6 * Kf.card) ≤ d / 6 :=
    div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
  have ev := (clu_facts hH hsep hη₀ hη₀6).and
    ((ev_lt_of_tendsto hκ (div_pos one_pos (by linarith : (0 : ℝ) < 4 * Kf.card))).and
      (hcard.eventually (eventually_ge_atTop (8 * (Kf.card : ℝ)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  have hsh : Tendsto (fun j => j + N₀) atTop atTop := tendsto_add_atTop_nat N₀
  exact finite_limit_inner (fun j => A (j + N₀)) (fun j => hA_ne _) (fun j => hA_sum _)
    (fun j => hA_diam _) (fun j => κ (j + N₀)) (fun j => hκ0 _) (hκ.comp hsh) (fun j => hdisc _)
    (hcard.comp hsh) Kf hKf (fun η hη => hsh.eventually (hH η hη)) hK0 hd hd1 hsep
    (fun j => by
      obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hN₀ (j + N₀) (Nat.le_add_left _ _)
      exact ⟨h1, h2, h3, h4.le, h5⟩)

/-- PTS Lemma 2.6 for uniform measures on finite sets: along a subsequence the supports converge
to `C_{1/2}` and the measures to `σ_{1/2}`. -/
theorem qual_finite (A : ℕ → Finset ℝ²) (hA_ne : ∀ j, (A j).Nonempty)
    (hA_sum : ∀ j, ∑ x ∈ A j, x = 0) (hA_diam : ∀ j, Metric.diam (A j : Set ℝ²) = 1)
    (κ : ℕ → ℝ) (hκ0 : ∀ j, 0 ≤ κ j) (hκ : Tendsto κ atTop (𝓝 0))
    (hdisc : ∀ j, ∀ p ∈ A j, ∀ q ∈ A j, ∀ r ≥ 0,
      (closedDiskCount (A j) p r : ℝ) - closedDiskCount (A j) q r ≤ κ j * (A j).card)
    (hcard : Tendsto (fun j => ((A j).card : ℝ)) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoHausdorff (fun j => (A (φ j) : Set ℝ²)) (circleSet (1 / 2)) ∧
      Tendsto (β := ProbabilityMeasure ℝ²)
        (fun j => (⟨unifMeas (A (φ j)), unifMeas_isProb (hA_ne (φ j))⟩ : ProbabilityMeasure ℝ²))
        atTop (𝓝 ⟨uniformCircleMeasure (1 / 2), inferInstance⟩) := by
  classical
  have hsub : ∀ j, (A j : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1 := fun j =>
    (normOfFinset (A j) (hA_ne j) (hA_sum j) (hA_diam j)).subset_closedBall_one
  have hprob : ∀ j, IsProbabilityMeasure (unifMeas (A j)) := fun j => unifMeas_isProb (hA_ne j)
  have hsupp1 : ∀ j, unifMeas (A j) (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0 := fun j =>
    measure_mono_null (Set.compl_subset_compl.mpr (hsub j)) (unifMeas_compl _)
  obtain ⟨φ₁, K, hφ₁, hKc, hKne, _, hH₁⟩ := exists_subseq_hausdorff_limit
    (fun j => (A j : Set ℝ²)) (fun j => (A j).finite_toSet.isCompact)
    (fun j => Finset.coe_nonempty.mpr (hA_ne j)) hsub
  obtain ⟨φ₂, ν, hν, hφ₂, hνsupp, hW⟩ := exists_subseq_weak_limit
    (fun k => unifMeas (A (φ₁ k))) (fun k => hprob _) (fun k => hsupp1 _)
  haveI := hν
  have hφ : StrictMono (φ₁ ∘ φ₂) := hφ₁.comp hφ₂
  have hH : TendstoHausdorff (fun j => (A ((φ₁ ∘ φ₂) j) : Set ℝ²)) K :=
    fun η hη => hφ₂.tendsto_atTop.eventually (hH₁ η hη)
  have hKdiam : Metric.diam K = 1 := by
    have := tendsto_diam_of_tendstoHausdorff
      (fun j => (A ((φ₁ ∘ φ₂) j)).finite_toSet.isBounded) hKc.isBounded hH
    simp only [hA_diam] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hνK : ν Kᶜ = 0 := supp_subset_of_tendstoHausdorff (fun j => hprob ((φ₁ ∘ φ₂) j))
    (fun j => unifMeas_compl _) hKc.isClosed hH hW
  have hνbary : ∫ x, x ∂ν = 0 := barycenter_eq_zero_of_weak_limit
    (fun j => hprob ((φ₁ ∘ φ₂) j)) (fun j => hsupp1 _)
    (fun j => by rw [integral_unifMeas, hA_sum, smul_zero]) hνsupp hW
  have hεlim : Tendsto (fun j => diskDiscrep (unifMeas (A ((φ₁ ∘ φ₂) j)))
      (A ((φ₁ ∘ φ₂) j) : Set ℝ²)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => ?_) (fun j => ?_) (hκ.comp hφ.tendsto_atTop)
    · haveI := hprob ((φ₁ ∘ φ₂) j)
      exact diskDiscrep_nonneg _ (Finset.coe_nonempty.mpr (hA_ne _))
    · have hn : (0 : ℝ) < (A ((φ₁ ∘ φ₂) j)).card := by exact_mod_cast (hA_ne _).card_pos
      refine (diskDiscrep_unifMeas_le _ (mul_nonneg (hκ0 _) hn.le) (hdisc _)).trans (le_of_eq ?_)
      field_simp
      rfl
  have heqb : ∀ p ∈ K, ∀ q ∈ K, ∀ r ≥ 0,
      (ν (Metric.closedBall p r)).toReal = (ν (Metric.closedBall q r)).toReal :=
    fun p hp q hq r hr => eq_closedBall_measure_of_limit (fun j => hprob ((φ₁ ∘ φ₂) j))
      (fun j => hsupp1 _) hνsupp hH hW hεlim hp hq hr
  by_cases hinf : K.Infinite
  · obtain ⟨hKeq, hνeq⟩ := limit_is_circle_of_infinite hKc hKne hKdiam hνK hνbary heqb hinf
    refine ⟨φ₁ ∘ φ₂, hφ, hKeq ▸ hH, ?_⟩
    have : (⟨ν, hν⟩ : ProbabilityMeasure ℝ²) = ⟨uniformCircleMeasure (1 / 2), inferInstance⟩ :=
      Subtype.ext hνeq
    rw [← this]
    exact hW
  · exfalso
    have hfin : K.Finite := Set.not_infinite.mp hinf
    obtain ⟨R, _, hRK⟩ := norm_const_of_eq_closedBall hKc hKne hνK hνbary heqb
    have hK0 : ∀ a ∈ hfin.toFinset, a ≠ 0 := by
      intro a ha h0
      rw [Set.Finite.mem_toFinset] at ha
      have hR0 : R = 0 := by rw [← hRK a ha, h0, norm_zero]
      have h1 : Metric.diam K ≤ 0 := Metric.diam_le_of_forall_dist_le le_rfl fun x hx y hy => by
        have hx0 : x = 0 := norm_eq_zero.mp (by rw [hRK x hx, hR0])
        have hy0 : y = 0 := norm_eq_zero.mp (by rw [hRK y hy, hR0])
        rw [hx0, hy0, dist_self]
      linarith
    exact finite_limit_false (fun j => A ((φ₁ ∘ φ₂) j)) (fun j => hA_ne _) (fun j => hA_sum _)
      (fun j => hA_diam _) (fun j => κ ((φ₁ ∘ φ₂) j)) (fun j => hκ0 _)
      (hκ.comp hφ.tendsto_atTop) (fun j => hdisc _) (hcard.comp hφ.tendsto_atTop) hfin.toFinset
      (by rw [hfin.coe_toFinset]; exact hH) hK0

end Erdos655.PTS
