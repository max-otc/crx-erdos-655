module

public import Erdos655.PTS.Finite

@[expose] public section

open Filter Finset EuclideanGeometry MeasureTheory Topology
open scoped ENNReal

namespace Erdos655.PTS

/-!
# Clusters, rescaling and the second scale (PTS Lemma 2.6, finite-limit exclusion)

For a finite set `A` near a finite limit `K`, the clusters `clu A d a` (`a ∈ K`), their total
diameter `cluScale`, the rescaled clusters `resc`, and the halves used at the second scale.
`second_scale_false` is the final contradiction of the two-scale argument.
-/

/-- Cluster of `A` around `a` at separation scale `d`. -/
noncomputable def clu (A : Finset ℝ²) (d : ℝ) (a : ℝ²) : Finset ℝ² :=
  A.filter (fun p => dist p a < d / 2)

/-- Sum of the cluster diameters. -/
noncomputable def cluScale (A : Finset ℝ²) (d : ℝ) (Kf : Finset ℝ²) : ℝ :=
  ∑ a ∈ Kf, Metric.diam (clu A d a : Set ℝ²)

/-- Rescaled set `(X - c_X) / u`. -/
noncomputable def resc (X : Finset ℝ²) (u : ℝ) : Finset ℝ² :=
  X.image (fun p => u⁻¹ • (p - centroid X))

lemma clu_subset (A : Finset ℝ²) (d : ℝ) (a : ℝ²) : clu A d a ⊆ A := Finset.filter_subset _ _

lemma clu_facts {A : ℕ → Finset ℝ²} {Kf : Finset ℝ²}
    (hH : TendstoHausdorff (fun j => (A j : Set ℝ²)) (Kf : Set ℝ²))
    {d : ℝ} (hsep : ∀ a ∈ Kf, ∀ b ∈ Kf, a ≠ b → d ≤ dist a b)
    {η : ℝ} (hη : 0 < η) (hηd : η ≤ d / 6) :
    ∀ᶠ j in atTop, (∀ p ∈ A j, ∃ a ∈ Kf, p ∈ clu (A j) d a) ∧
      (∀ a ∈ Kf, ∀ p ∈ clu (A j) d a, dist p a < η) ∧
      (∀ a ∈ Kf, (clu (A j) d a).Nonempty) := by
  filter_upwards [hH η hη] with j hj
  obtain ⟨h1, h2⟩ := hj
  refine ⟨fun p hp => ?_, fun a ha p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨q, hq, hpq⟩ := h1 p hp
    exact ⟨q, hq, Finset.mem_filter.mpr ⟨hp, by linarith⟩⟩
  · obtain ⟨hpA, hpa⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, hq, hpq⟩ := h1 p hpA
    by_cases hqa : q = a
    · rw [← hqa]; exact hpq
    · exfalso
      have h3 := hsep a ha q hq (Ne.symm hqa)
      have h4 := dist_triangle_left a q p
      linarith
  · obtain ⟨p, hp, hpa⟩ := h2 a ha
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, by linarith⟩⟩

lemma clu_sep {A Kf : Finset ℝ²} {d η : ℝ}
    (hsep : ∀ a ∈ Kf, ∀ b ∈ Kf, a ≠ b → d ≤ dist a b)
    (hrad : ∀ a ∈ Kf, ∀ p ∈ clu A d a, dist p a < η) (hηd : η ≤ d / 6)
    {a b : ℝ²} (ha : a ∈ Kf) (hb : b ∈ Kf) (hab : a ≠ b) {p q : ℝ²}
    (hp : p ∈ clu A d a) (hq : q ∈ clu A d b) : 2 * d / 3 < dist p q := by
  have h1 := hsep a ha b hb hab
  have h2 := hrad a ha p hp
  have h3 := hrad b hb q hq
  have h4 := dist_triangle4 a p q b
  rw [dist_comm a p] at h4
  linarith

lemma diam_clu_le {A Kf : Finset ℝ²} {d η : ℝ}
    (hrad : ∀ a ∈ Kf, ∀ p ∈ clu A d a, dist p a < η) (hη : 0 < η) {a : ℝ²} (ha : a ∈ Kf) :
    Metric.diam (clu A d a : Set ℝ²) ≤ 2 * η := by
  refine Metric.diam_le_of_forall_dist_le (by linarith) fun p hp q hq => ?_
  have h1 := hrad a ha p hp
  have h2 := hrad a ha q hq
  have h3 := dist_triangle_right p q a
  linarith

lemma diam_clu_le_scale (A Kf : Finset ℝ²) (d : ℝ) {a : ℝ²} (ha : a ∈ Kf) :
    Metric.diam (clu A d a : Set ℝ²) ≤ cluScale A d Kf :=
  Finset.single_le_sum (f := fun a => Metric.diam (clu A d a : Set ℝ²))
    (fun _ _ => Metric.diam_nonneg) ha

lemma cluScale_le {A Kf : Finset ℝ²} {d η : ℝ}
    (hrad : ∀ a ∈ Kf, ∀ p ∈ clu A d a, dist p a < η) (hη : 0 < η) :
    cluScale A d Kf ≤ Kf.card * (2 * η) := by
  unfold cluScale
  calc ∑ a ∈ Kf, Metric.diam (clu A d a : Set ℝ²) ≤ ∑ _a ∈ Kf, 2 * η :=
        Finset.sum_le_sum fun a ha => diam_clu_le hrad hη ha
    _ = Kf.card * (2 * η) := by rw [Finset.sum_const, nsmul_eq_mul]

lemma cluScale_pos {A Kf : Finset ℝ²} {d : ℝ} {a : ℝ²} (ha : a ∈ Kf)
    (h2 : 1 < (clu A d a).card) : 0 < cluScale A d Kf :=
  lt_of_lt_of_le (diam_pos_of_one_lt_card h2) (diam_clu_le_scale A Kf d ha)

/-- Isolated balanced pieces: each piece holds at least `|A| / |I| - k` points. -/
lemma card_piece_lower_aux {A : Finset ℝ²} {k : ℝ}
    (hdisc : ∀ p ∈ A, ∀ q ∈ A, ∀ r ≥ 0, (closedDiskCount A p r : ℝ) - closedDiskCount A q r ≤ k)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (F : ι → Finset ℝ²)
    (hF_sub : ∀ i ∈ I, F i ⊆ A) (hcov : ∀ p ∈ A, ∃ i ∈ I, p ∈ F i)
    (hne : ∀ i ∈ I, (F i).Nonempty) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hin : ∀ i ∈ I, ∀ y ∈ F i, ∀ q ∈ F i, dist q y ≤ ρ)
    (hout : ∀ i ∈ I, ∀ y ∈ F i, ∀ q ∈ A, q ∉ F i → ρ < dist q y)
    {i : ι} (hi : i ∈ I) : (A.card : ℝ) ≤ I.card * ((F i).card + k) := by
  refine card_le_of_balanced A I F hcov (fun i hi i' hi' => ?_) hi
  obtain ⟨y, hy⟩ := hne i hi
  obtain ⟨y', hy'⟩ := hne i' hi'
  have e1 := closedDiskCount_eq_card (hF_sub i hi) (hin i hi y hy) (hout i hi y hy)
  have e2 := closedDiskCount_eq_card (hF_sub i' hi') (hin i' hi' y' hy') (hout i' hi' y' hy')
  have := hdisc y' (hF_sub i' hi' hy') y (hF_sub i hi hy) ρ hρ
  rw [e1, e2] at this
  linarith

lemma centroid_sub_eq_avg {B : Finset ℝ²} (hB : B.Nonempty) (c : ℝ²) :
    centroid B - c = ((B.card : ℝ)⁻¹) • ∑ q ∈ B, (q - c) := by
  have hc : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  unfold centroid
  rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ (B.card) c,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Cluster sizes: each cluster holds at least `|A| / |K| - k` points. -/
lemma clu_card_lower {A Kf : Finset ℝ²} {d η k : ℝ} (hd : 0 < d)
    (hdisc : ∀ p ∈ A, ∀ q ∈ A, ∀ r ≥ 0, (closedDiskCount A p r : ℝ) - closedDiskCount A q r ≤ k)
    (hsep : ∀ a ∈ Kf, ∀ b ∈ Kf, a ≠ b → d ≤ dist a b)
    (hcov : ∀ p ∈ A, ∃ a ∈ Kf, p ∈ clu A d a)
    (hrad : ∀ a ∈ Kf, ∀ p ∈ clu A d a, dist p a < η) (hη : 0 < η) (hηd : η ≤ d / 6)
    (hne : ∀ a ∈ Kf, (clu A d a).Nonempty) :
    (∀ a ∈ Kf, ∀ b ∈ Kf, ((clu A d b).card : ℝ) ≤ (clu A d a).card + k) ∧
      ∀ a ∈ Kf, (A.card : ℝ) ≤ Kf.card * ((clu A d a).card + k) := by
  classical
  have hin : ∀ a ∈ Kf, ∀ y ∈ clu A d a, ∀ q ∈ clu A d a, dist q y ≤ d / 3 := by
    intro a ha y hy q hq
    have h1 := hrad a ha y hy
    have h2 := hrad a ha q hq
    have h3 := dist_triangle_right q y a
    linarith
  have hout : ∀ a ∈ Kf, ∀ y ∈ clu A d a, ∀ q ∈ A, q ∉ clu A d a → d / 3 < dist q y := by
    intro a ha y hy q hqA hqa
    obtain ⟨b, hb, hqb⟩ := hcov q hqA
    have hba : b ≠ a := fun h => hqa (h ▸ hqb)
    have := clu_sep hsep hrad hηd hb ha hba hqb hy
    linarith
  have hbal : ∀ a ∈ Kf, ∀ b ∈ Kf, ((clu A d b).card : ℝ) ≤ (clu A d a).card + k := by
    intro a ha b hb
    obtain ⟨y, hy⟩ := hne a ha
    obtain ⟨y', hy'⟩ := hne b hb
    have e1 := closedDiskCount_eq_card (clu_subset A d a) (hin a ha y hy) (hout a ha y hy)
    have e2 := closedDiskCount_eq_card (clu_subset A d b) (hin b hb y' hy') (hout b hb y' hy')
    have := hdisc y' (clu_subset A d b hy') y (clu_subset A d a hy) (d / 3) (by linarith)
    rw [e1, e2] at this
    linarith
  exact ⟨hbal, fun a ha => card_le_of_balanced A Kf (clu A d) hcov hbal ha⟩

/-! ### Rescaled clusters -/

lemma resc_inj {u : ℝ} (hu : 0 < u) (c : ℝ²) :
    Function.Injective (fun p : ℝ² => u⁻¹ • (p - c)) := by
  intro p q h
  have h' : u⁻¹ • (p - c) = u⁻¹ • (q - c) := h
  exact sub_left_inj.mp (smul_right_injective ℝ² (inv_ne_zero hu.ne') h')

lemma dist_resc {u : ℝ} (hu : 0 < u) (c p q : ℝ²) :
    dist (u⁻¹ • (p - c)) (u⁻¹ • (q - c)) = u⁻¹ * dist p q := by
  rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), dist_sub_right]

lemma mem_resc {X : Finset ℝ²} {u : ℝ} {x : ℝ²} (hx : x ∈ resc X u) :
    ∃ p ∈ X, u⁻¹ • (p - centroid X) = x := by
  obtain ⟨p, hp, h⟩ := Finset.mem_image.mp hx
  exact ⟨p, hp, h⟩

lemma resc_mem {X : Finset ℝ²} (u : ℝ) {p : ℝ²} (hp : p ∈ X) :
    u⁻¹ • (p - centroid X) ∈ resc X u :=
  Finset.mem_image_of_mem _ hp

lemma resc_card {X : Finset ℝ²} {u : ℝ} (hu : 0 < u) : (resc X u).card = X.card :=
  Finset.card_image_of_injective _ (resc_inj hu _)

lemma resc_nonempty {X : Finset ℝ²} (hX : X.Nonempty) (u : ℝ) : (resc X u).Nonempty :=
  hX.image _

lemma sum_resc {X : Finset ℝ²} (hX : X.Nonempty) {u : ℝ} (hu : 0 < u) :
    ∑ x ∈ resc X u, x = 0 := by
  unfold resc
  rw [Finset.sum_image (fun p _ q _ h => resc_inj hu _ h), ← Finset.smul_sum,
    Finset.sum_sub_distrib, Finset.sum_const]
  have hc : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  have : X.card • centroid X = ∑ x ∈ X, x := by
    unfold centroid
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [this, sub_self, smul_zero]

lemma diam_resc {X : Finset ℝ²} {u : ℝ} (hu : 0 < u) :
    Metric.diam (resc X u : Set ℝ²) = u⁻¹ * Metric.diam (X : Set ℝ²) :=
  diam_image_of_dist_eq (inv_nonneg.mpr hu.le) (dist_resc hu _)

lemma dist_le_diam_of_centroid {X : Finset ℝ²} (hX : X.Nonempty) {p : ℝ²} (hp : p ∈ X) :
    dist p (centroid X) ≤ Metric.diam (X : Set ℝ²) := by
  rw [dist_comm]
  exact dist_centroid_le hX fun q hq => dist_le_diam_finset hq hp

lemma norm_resc_le {X : Finset ℝ²} (hX : X.Nonempty) {u : ℝ} (hu : 0 < u)
    (hdu : Metric.diam (X : Set ℝ²) ≤ u) {p : ℝ²} (hp : p ∈ X) :
    ‖u⁻¹ • (p - centroid X)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), ← dist_eq_norm]
  rw [inv_mul_le_iff₀ hu, mul_one]
  exact (dist_le_diam_of_centroid hX hp).trans hdu

lemma resc_subset_closedBall {X : Finset ℝ²} (hX : X.Nonempty) {u : ℝ} (hu : 0 < u)
    (hdu : Metric.diam (X : Set ℝ²) ≤ u) :
    (resc X u : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1 := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_resc (Finset.mem_coe.mp hx)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_resc_le hX hu hdu hp

lemma unifMeas_resc_closedBall_toReal {X : Finset ℝ²} {u : ℝ} (hu : 0 < u) (p : ℝ²) (r : ℝ) :
    (unifMeas (resc X u) (Metric.closedBall (u⁻¹ • (p - centroid X)) r)).toReal =
      ((X.filter (fun q => dist q p ≤ r * u)).card : ℝ) / X.card := by
  classical
  rw [unifMeas_toReal, resc_card hu]
  congr 2
  unfold resc
  rw [Finset.filter_image, Finset.card_image_of_injective _ (resc_inj hu _)]
  congr 1
  apply Finset.filter_congr
  intro q _
  change u⁻¹ • (q - centroid X) ∈ Metric.closedBall (u⁻¹ • (p - centroid X)) r ↔ _
  rw [Metric.mem_closedBall, dist_resc hu, inv_mul_le_iff₀ hu, mul_comm]

/-- Cross-discrepancy of rescaled clusters at one index. -/
lemma resc_cross {A Kf : Finset ℝ²} {d u k L : ℝ} (hu : 0 < u) (hL : 0 < L)
    (hdisc : ∀ p ∈ A, ∀ q ∈ A, ∀ r ≥ 0, (closedDiskCount A p r : ℝ) - closedDiskCount A q r ≤ k)
    (hcov : ∀ p ∈ A, ∃ a ∈ Kf, p ∈ clu A d a)
    (hcsep : ∀ a ∈ Kf, ∀ b ∈ Kf, a ≠ b → ∀ p ∈ clu A d a, ∀ q ∈ clu A d b, u < dist p q)
    (hdu : ∀ a ∈ Kf, Metric.diam (clu A d a : Set ℝ²) ≤ u)
    (hbal : ∀ a ∈ Kf, ∀ b ∈ Kf, ((clu A d b).card : ℝ) ≤ (clu A d a).card + k)
    (hlow : ∀ a ∈ Kf, L ≤ ((clu A d a).card : ℝ))
    {a b : ℝ²} (ha : a ∈ Kf) (hb : b ∈ Kf) {x y : ℝ²}
    (hx : x ∈ resc (clu A d a) u) (hy : y ∈ resc (clu A d b) u) {r : ℝ} (hr : 0 ≤ r) :
    |(unifMeas (resc (clu A d a) u) (Metric.closedBall x r)).toReal -
      (unifMeas (resc (clu A d b) u) (Metric.closedBall y r)).toReal| ≤ 2 * k / L := by
  obtain ⟨p, hp, rfl⟩ := mem_resc hx
  obtain ⟨q, hq, rfl⟩ := mem_resc hy
  rw [unifMeas_resc_closedBall_toReal hu, unifMeas_resc_closedBall_toReal hu]
  have hxa : (0 : ℝ) < (clu A d a).card := hL.trans_le (hlow a ha)
  have hxb : (0 : ℝ) < (clu A d b).card := hL.trans_le (hlow b hb)
  have hk : 0 ≤ k := by
    have := hbal a ha a ha
    linarith
  rcases le_or_gt 1 r with hr1 | hr1
  · have hur : u ≤ r * u := le_mul_of_one_le_left hu.le hr1
    have e1 : (clu A d a).filter (fun q' => dist q' p ≤ r * u) = clu A d a :=
      Finset.filter_true_of_mem fun q' hq' => ((dist_le_diam_finset hq' hp).trans (hdu a ha)).trans hur
    have e2 : (clu A d b).filter (fun q' => dist q' q ≤ r * u) = clu A d b :=
      Finset.filter_true_of_mem fun q' hq' => ((dist_le_diam_finset hq' hq).trans (hdu b hb)).trans hur
    rw [e1, e2, div_self hxa.ne', div_self hxb.ne', sub_self, abs_zero]
    exact div_nonneg (by linarith) hL.le
  · have hiso : ∀ c ∈ Kf, ∀ y ∈ clu A d c,
        ((clu A d c).filter (fun q' => dist q' y ≤ r * u)).card = closedDiskCount A y (r * u) := by
      intro c hc y hy
      unfold closedDiskCount
      congr 1
      ext q'
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hq'c, hd⟩
        exact ⟨clu_subset A d c hq'c, hd⟩
      · rintro ⟨hq'A, hd⟩
        refine ⟨?_, hd⟩
        obtain ⟨c', hc', hq'c'⟩ := hcov q' hq'A
        by_cases h : c' = c
        · rw [← h]; exact hq'c'
        · exfalso
          have h1 := hcsep c' hc' c hc h q' hq'c' y hy
          have h2 : r * u < u := by have := mul_lt_mul_of_pos_right hr1 hu; linarith
          linarith
    have hNq : (((clu A d b).filter (fun q' => dist q' q ≤ r * u)).card : ℝ) ≤ (clu A d b).card := by
      exact_mod_cast Finset.card_filter_le _ _
    rw [hiso a ha p hp, hiso b hb q hq] at *
    have hN : |(closedDiskCount A p (r * u) : ℝ) - closedDiskCount A q (r * u)| ≤ k := by
      have hru : 0 ≤ r * u := mul_nonneg hr hu.le
      rw [abs_le]
      constructor
      · linarith [hdisc q (clu_subset A d b hq) p (clu_subset A d a hp) (r * u) hru]
      · exact hdisc p (clu_subset A d a hp) q (clu_subset A d b hq) (r * u) hru
    have hX : |((clu A d a).card : ℝ) - (clu A d b).card| ≤ k := by
      rw [abs_le]
      constructor
      · linarith [hbal a ha b hb]
      · linarith [hbal b hb a ha]
    calc _ ≤ 2 * k / (clu A d a).card :=
          abs_div_sub_div_le hxa hxb (Nat.cast_nonneg _) hNq hN hX
      _ ≤ 2 * k / L := div_le_div_of_nonneg_left (by linarith) hL (hlow a ha)

/-- First-scale width bound at one index (Lemma 2.4 with `U = A`, `s = 1`, `w = u`). -/
lemma first_width {A Kf : Finset ℝ²} (hA : A.Nonempty) (hsum : ∑ x ∈ A, x = 0)
    (hdiam : Metric.diam (A : Set ℝ²) = 1) {k : ℝ} (hk : 0 ≤ k)
    (hdisc : ∀ p ∈ A, ∀ q ∈ A, ∀ r ≥ 0, (closedDiskCount A p r : ℝ) - closedDiskCount A q r ≤ k)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hsep : ∀ a ∈ Kf, ∀ b ∈ Kf, a ≠ b → d ≤ dist a b)
    (hcov : ∀ p ∈ A, ∃ a ∈ Kf, p ∈ clu A d a)
    {η : ℝ} (hη : 0 < η) (hηd : η ≤ d / (6 * Kf.card))
    (hrad : ∀ a ∈ Kf, ∀ p ∈ clu A d a, dist p a < η)
    (hne : ∀ a ∈ Kf, (clu A d a).Nonempty)
    (hu : 0 < cluScale A d Kf) {a : ℝ²} (ha : a ∈ Kf) {p p' : ℝ²}
    (hp : p ∈ clu A d a) (hp' : p' ∈ clu A d a) :
    |inner ℝ (p - p') (centroid (clu A d a))| ≤
      ((8 * (Kf.card : ℝ) + 1) * (k / A.card) / (((clu A d a).card : ℝ) / A.card)) * 1 *
        cluScale A d Kf := by
  classical
  have hm : (1 : ℝ) ≤ Kf.card := by exact_mod_cast Finset.card_pos.mpr ⟨a, ha⟩
  have hη6 : η ≤ d / 6 := hηd.trans (div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith))
  have hu_le : cluScale A d Kf ≤ d / 3 := by
    have h1 := cluScale_le (d := d) hrad hη
    have h2 : (Kf.card : ℝ) * (2 * η) ≤ d / 3 := by
      have : (Kf.card : ℝ) * η ≤ d / 6 := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < 6 * Kf.card)] at hηd
        linarith
      linarith
    linarith
  have hbU : Kf.biUnion (clu A d) = A := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨b, _, hx⟩; exact clu_subset A d b hx
    · intro hx; exact hcov x hx
  have key := width_finset A hA hsum hdiam hk hdisc Kf (clu A d)
    (fun b _ => clu_subset A d b) hcov hne (s := 1) hu (by linarith)
    (fun b hb => diam_clu_le_scale A Kf d hb)
    (fun b hb b' hb' hne' q hq q' hq' => by
      have hbb : b ≠ b' := fun h => hne' (h ▸ rfl)
      have := clu_sep hsep hrad hη6 hb hb' hbb hq hq'
      linarith)
    Kf (Finset.Subset.refl _) (by rw [hbU, hdiam])
    (fun x _ z hz hzU => absurd (by rw [hbU]; exact hz) hzU) ha hp hp'
  rw [hbU, (sum_eq_zero_iff_centroid hA).mp hsum, sub_zero] at key
  exact key

/-! ### Second scale -/

/-- Halves of a cluster, split by the sign of `⟪p - c, z a⟫`. -/
noncomputable def half (A : Finset ℝ²) (d : ℝ) (z : ℝ² → ℝ²) (ab : ℝ² × Bool) : Finset ℝ² :=
  (clu A d ab.1).filter
    (fun p => decide (0 < inner ℝ (p - centroid (clu A d ab.1)) (z ab.1)) = ab.2)

lemma half_subset (A : Finset ℝ²) (d : ℝ) (z : ℝ² → ℝ²) (ab : ℝ² × Bool) :
    half A d z ab ⊆ clu A d ab.1 := Finset.filter_subset _ _

lemma mem_half_self {A : Finset ℝ²} {d : ℝ} {z : ℝ² → ℝ²} {a p : ℝ²} (hp : p ∈ clu A d a) :
    p ∈ half A d z (a, decide (0 < inner ℝ (p - centroid (clu A d a)) (z a))) :=
  Finset.mem_filter.mpr ⟨hp, rfl⟩

lemma mem_half_iff {A : Finset ℝ²} {d : ℝ} {z : ℝ² → ℝ²} {a p : ℝ²} {b : Bool} :
    p ∈ half A d z (a, b) ↔
      p ∈ clu A d a ∧ decide (0 < inner ℝ (p - centroid (clu A d a)) (z a)) = b :=
  Finset.mem_filter

/-- `‖e‖ ≤ |⟪e,a⟫| / ‖a‖ + |⟪e,z⟫| / ‖z‖` for orthogonal nonzero `a, z` in `ℝ²`. -/
lemma norm_le_of_orth {a z : ℝ²} (ha : a ≠ 0) (hz : z ≠ 0) (haz : inner ℝ a z = 0) (e : ℝ²) :
    ‖e‖ ≤ |inner ℝ e a| / ‖a‖ + |inner ℝ e z| / ‖z‖ := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hza : inner ℝ z a = 0 := by rw [real_inner_comm]; exact haz
  set r : ℝ² := e - (inner ℝ e a / ‖a‖ ^ 2) • a - (inner ℝ e z / ‖z‖ ^ 2) • z with hr
  have hra : inner ℝ r a = 0 := by
    rw [hr, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hza]
    field_simp
    ring
  have hrz : inner ℝ r z = 0 := by
    rw [hr, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, haz]
    field_simp
    ring
  have hr0 : r = 0 := eq_zero_of_orthogonal_basis_R2 ha hz haz hra hrz
  have he : e = (inner ℝ e a / ‖a‖ ^ 2) • a + (inner ℝ e z / ‖z‖ ^ 2) • z := by
    have : e - (inner ℝ e a / ‖a‖ ^ 2) • a - (inner ℝ e z / ‖z‖ ^ 2) • z = 0 := by rw [← hr, hr0]
    rw [sub_sub, sub_eq_zero] at this
    exact this
  calc ‖e‖ = ‖(inner ℝ e a / ‖a‖ ^ 2) • a + (inner ℝ e z / ‖z‖ ^ 2) • z‖ := by rw [← he]
    _ ≤ ‖(inner ℝ e a / ‖a‖ ^ 2) • a‖ + ‖(inner ℝ e z / ‖z‖ ^ 2) • z‖ := norm_add_le _ _
    _ = |inner ℝ e a| / ‖a‖ + |inner ℝ e z| / ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
          abs_of_pos (pow_pos hna 2), abs_of_pos (pow_pos hnz 2)]
        field_simp

/-- Sign classification of a rescaled point near `z` or `-z`. -/
lemma resc_near_of_sign {x z : ℝ²} {η : ℝ} (hηz : 2 * η ≤ ‖z‖)
    (hnear : dist x z < η ∨ dist x (-z) < η) :
    (0 < inner ℝ x z → dist x z < η) ∧ (¬ 0 < inner ℝ x z → dist x (-z) < η) := by
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hzz : inner ℝ z z = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
  have hη0 : 0 < η := by
    rcases hnear with h | h <;> exact lt_of_le_of_lt dist_nonneg h
  have hz_pos : 0 < ‖z‖ := by linarith
  have h5 : η * ‖z‖ ≤ ‖z‖ ^ 2 / 2 := by linarith [mul_le_mul_of_nonneg_right hηz hz0, sq ‖z‖]
  have h6 : 0 < ‖z‖ ^ 2 := pow_pos hz_pos 2
  constructor
  · intro hpos
    rcases hnear with h | h
    · exact h
    · exfalso
      have h1 : inner ℝ x z = inner ℝ (x - -z) z - ‖z‖ ^ 2 := by
        rw [inner_sub_left, inner_neg_left, hzz]; ring
      have h2 : inner ℝ (x - -z) z ≤ ‖x - -z‖ * ‖z‖ := real_inner_le_norm _ _
      rw [← dist_eq_norm] at h2
      have h3 : dist x (-z) * ‖z‖ ≤ η * ‖z‖ := mul_le_mul_of_nonneg_right h.le hz0
      linarith
  · intro hneg
    rcases hnear with h | h
    · exfalso
      have h1 : inner ℝ x z = inner ℝ (x - z) z + ‖z‖ ^ 2 := by
        rw [inner_sub_left, hzz]; ring
      have h2 : -(‖x - z‖ * ‖z‖) ≤ inner ℝ (x - z) z := by
        have := abs_real_inner_le_norm (x - z) z
        rw [abs_le] at this; linarith
      rw [← dist_eq_norm] at h2
      have h3 : dist x z * ‖z‖ ≤ η * ‖z‖ := mul_le_mul_of_nonneg_right h.le hz0
      have h4 : inner ℝ x z ≤ 0 := not_lt.mp hneg
      linarith
    · exact h

/-- One index of the second scale: a unit-size direction nearly orthogonal to `a` and `z a`. -/
lemma second_scale_step {A : Finset ℝ²} (hA : A.Nonempty) (hsum : ∑ x ∈ A, x = 0)
    (hdiam : Metric.diam (A : Set ℝ²) = 1) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hdisc : ∀ p ∈ A, ∀ q ∈ A, ∀ r ≥ 0,
      (closedDiskCount A p r : ℝ) - closedDiskCount A q r ≤ κ * A.card)
    {Kf : Finset ℝ²} (hKf : Kf.Nonempty) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hsep : ∀ a ∈ Kf, ∀ b ∈ Kf, a ≠ b → d ≤ dist a b)
    {z : ℝ² → ℝ²} (hz1 : ∀ a ∈ Kf, ‖z a‖ ≤ 1)
    {ζ : ℝ} (hζ : 0 < ζ) (hζz : ∀ a ∈ Kf, ζ ≤ ‖z a‖)
    {η : ℝ} (hη : 0 < η) (hηd : η ≤ d / (13 * Kf.card)) (hηζ : η ≤ ζ / (4 * Kf.card))
    (hκm : κ ≤ 1 / (4 * Kf.card)) (hn : 8 * (Kf.card : ℝ) ≤ A.card)
    (hcov : ∀ p ∈ A, ∃ a ∈ Kf, p ∈ clu A d a)
    (hrad : ∀ a ∈ Kf, ∀ p ∈ clu A d a, dist p a < η)
    (hT : ∀ a ∈ Kf, ∀ p ∈ clu A d a,
      dist ((cluScale A d Kf)⁻¹ • (p - centroid (clu A d a))) (z a) < η ∨
      dist ((cluScale A d Kf)⁻¹ • (p - centroid (clu A d a))) (-z a) < η)
    (hT2 : ∀ a ∈ Kf,
      (∃ p ∈ clu A d a, dist ((cluScale A d Kf)⁻¹ • (p - centroid (clu A d a))) (z a) < η) ∧
      (∃ p ∈ clu A d a, dist ((cluScale A d Kf)⁻¹ • (p - centroid (clu A d a))) (-z a) < η)) :
    ∃ a ∈ Kf, ∃ e : ℝ², 1 / (2 * Kf.card) ≤ ‖e‖ ∧ ‖e‖ ≤ 1 ∧
      |inner ℝ e a| ≤ 4 * Kf.card * (16 * Kf.card + 1) * κ + η ∧
      |inner ℝ e (z a)| ≤ 4 * Kf.card * (16 * Kf.card + 1) * κ + η := by
  classical
  set m : ℝ := (Kf.card : ℝ) with hm_def
  set n : ℝ := (A.card : ℝ) with hn_def
  set u : ℝ := cluScale A d Kf with hu_def
  have hm1 : (1 : ℝ) ≤ m := by rw [hm_def]; exact_mod_cast Finset.card_pos.mpr hKf
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by rw [hn_def]; exact_mod_cast hA.card_pos
  have hη6 : η ≤ d / 6 := hηd.trans (div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith))
  have hmη : m * η ≤ d / 13 := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 13 * m)] at hηd
    linarith
  have hmηζ : m * η ≤ ζ / 4 := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * m)] at hηζ
    linarith
  have hζ1 : ζ ≤ 1 := by
    obtain ⟨a, ha⟩ := hKf
    exact (hζz a ha).trans (hz1 a ha)
  have hηζ' : η ≤ ζ / 4 :=
    hηζ.trans (div_le_div_of_nonneg_left hζ.le (by norm_num) (by linarith))
  have hmκ : m * κ ≤ 1 / 4 := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * m)] at hκm
    linarith
  have hne : ∀ a ∈ Kf, (clu A d a).Nonempty := fun a ha => by
    obtain ⟨p, hp, _⟩ := (hT2 a ha).1
    exact ⟨p, hp⟩
  -- cluster sizes
  obtain ⟨_, hclow⟩ := clu_card_lower hd hdisc hsep hcov hrad hη hη6 hne
  have hclu_big : ∀ a ∈ Kf, 1 < (clu A d a).card := by
    intro a ha
    have h1 := hclow a ha
    have h3' : m * (κ * n) ≤ n / 4 := by linarith [mul_le_mul_of_nonneg_right hmκ hn0.le]
    have h3 : n ≤ m * (clu A d a).card + n / 4 := by linarith
    have h5 : (2 : ℝ) ≤ (clu A d a).card := by
      by_contra hc
      push Not at hc
      have : m * (clu A d a).card < m * 2 := mul_lt_mul_of_pos_left hc hm0
      linarith
    exact_mod_cast (show (1 : ℝ) < (clu A d a).card by linarith)
  obtain ⟨a₁, ha₁⟩ := hKf
  have hu : 0 < u := cluScale_pos ha₁ (hclu_big a₁ ha₁)
  have hu_le : u ≤ m * (2 * η) := cluScale_le hrad hη
  have hdu : ∀ a ∈ Kf, Metric.diam (clu A d a : Set ℝ²) ≤ u := fun a ha => diam_clu_le_scale A Kf d ha
  -- rescaled positions and signs
  set x : ℝ² → ℝ² → ℝ² := fun a p => u⁻¹ • (p - centroid (clu A d a)) with hx_def
  set σ : ℝ² → Bool → ℝ² := fun a b => if b then z a else -z a with hσ_def
  have hxinner : ∀ a p, inner ℝ (x a p) (z a) = u⁻¹ * inner ℝ (p - centroid (clu A d a)) (z a) :=
    fun a p => real_inner_smul_left _ _ _
  have hclass : ∀ a ∈ Kf, ∀ b : Bool, ∀ p ∈ half A d z (a, b), dist (x a p) (σ a b) < η := by
    intro a ha b p hp
    obtain ⟨hpc, hpb⟩ := mem_half_iff.mp hp
    have h2η : 2 * η ≤ ‖z a‖ := by linarith [hζz a ha]
    obtain ⟨hpos, hneg⟩ := resc_near_of_sign h2η (hT a ha p hpc)
    have hsign : (0 < inner ℝ (x a p) (z a)) ↔ (0 < inner ℝ (p - centroid (clu A d a)) (z a)) := by
      rw [hxinner, mul_pos_iff_of_pos_left (inv_pos.mpr hu)]
    cases b with
    | true =>
      simp only [decide_eq_true_eq] at hpb
      simp only [hσ_def, ↓reduceIte]
      exact hpos (hsign.mpr hpb)
    | false =>
      simp only [decide_eq_false_iff_not] at hpb
      simp only [hσ_def, Bool.false_eq_true, ↓reduceIte]
      exact hneg (fun h => hpb (hsign.mp h))
  have hdx : ∀ a, ∀ p q, dist p q = u * dist (x a p) (x a q) := by
    intro a p q
    show dist p q = u * dist (u⁻¹ • (p - centroid (clu A d a))) (u⁻¹ • (q - centroid (clu A d a)))
    rw [dist_resc hu, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  -- half geometry
  have hhalf_diam : ∀ a ∈ Kf, ∀ b : Bool, Metric.diam (half A d z (a, b) : Set ℝ²) ≤ 2 * η * u := by
    intro a ha b
    refine Metric.diam_le_of_forall_dist_le (by have := mul_pos hη hu; linarith) fun p hp q hq => ?_
    rw [hdx a]
    have h1 := hclass a ha b p hp
    have h2 := hclass a ha b q hq
    have h3 := dist_triangle_right (x a p) (x a q) (σ a b)
    have h4 : u * dist (x a p) (x a q) ≤ u * (η + η) :=
      mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1.le h2.le)) hu.le
    linarith
  have hσ_dist : ∀ a ∈ Kf, dist (σ a true) (σ a false) = 2 * ‖z a‖ := by
    intro a _
    simp only [hσ_def, Bool.false_eq_true, ↓reduceIte]
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_two]
  have hhalf_sep : ∀ a ∈ Kf, ∀ p ∈ half A d z (a, true), ∀ q ∈ half A d z (a, false),
      u * (2 * ζ - 2 * η) < dist p q := by
    intro a ha p hp q hq
    rw [hdx a]
    have h1 := hclass a ha true p hp
    have h2 := hclass a ha false q hq
    have h3 := dist_triangle4 (σ a true) (x a p) (x a q) (σ a false)
    rw [hσ_dist a ha, dist_comm (σ a true)] at h3
    have h4 := hζz a ha
    have h5 : 2 * ζ - 2 * η < dist (x a p) (x a q) := by linarith
    exact mul_lt_mul_of_pos_left h5 hu
  have hhalf_ne : ∀ a ∈ Kf, ∀ b : Bool, (half A d z (a, b)).Nonempty := by
    intro a ha b
    have h2η : 2 * η ≤ ‖z a‖ := by linarith [hζz a ha]
    have hzpos : 0 < ‖z a‖ := lt_of_lt_of_le hζ (hζz a ha)
    have hzz : inner ℝ (z a) (z a) = ‖z a‖ ^ 2 := real_inner_self_eq_norm_sq _
    cases b with
    | true =>
      obtain ⟨p, hp, hd'⟩ := (hT2 a ha).1
      refine ⟨p, mem_half_iff.mpr ⟨hp, ?_⟩⟩
      simp only [decide_eq_true_eq]
      have h1 : inner ℝ (x a p) (z a) = inner ℝ (x a p - z a) (z a) + ‖z a‖ ^ 2 := by
        rw [inner_sub_left, hzz]; ring
      have h2 : -(‖x a p - z a‖ * ‖z a‖) ≤ inner ℝ (x a p - z a) (z a) := by
        have := abs_real_inner_le_norm (x a p - z a) (z a)
        rw [abs_le] at this; linarith
      rw [← dist_eq_norm] at h2
      have h3 : dist (x a p) (z a) * ‖z a‖ ≤ η * ‖z a‖ := mul_le_mul_of_nonneg_right hd'.le (norm_nonneg _)
      have h5 : η * ‖z a‖ ≤ ‖z a‖ ^ 2 / 2 := by
        linarith [mul_le_mul_of_nonneg_right h2η (norm_nonneg (z a)), sq (‖z a‖)]
      have h6 : 0 < ‖z a‖ ^ 2 := pow_pos hzpos 2
      have h4 : 0 < inner ℝ (x a p) (z a) := by linarith
      rw [hxinner] at h4
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hu)).mp h4
    | false =>
      obtain ⟨p, hp, hd'⟩ := (hT2 a ha).2
      refine ⟨p, mem_half_iff.mpr ⟨hp, ?_⟩⟩
      simp only [decide_eq_false_iff_not]
      have h1 : inner ℝ (x a p) (z a) = inner ℝ (x a p - -z a) (z a) - ‖z a‖ ^ 2 := by
        rw [inner_sub_left, inner_neg_left, hzz]; ring
      have h2 : inner ℝ (x a p - -z a) (z a) ≤ ‖x a p - -z a‖ * ‖z a‖ := real_inner_le_norm _ _
      rw [← dist_eq_norm] at h2
      have h3 : dist (x a p) (-z a) * ‖z a‖ ≤ η * ‖z a‖ := mul_le_mul_of_nonneg_right hd'.le (norm_nonneg _)
      have h5 : η * ‖z a‖ ≤ ‖z a‖ ^ 2 / 2 := by
        linarith [mul_le_mul_of_nonneg_right h2η (norm_nonneg (z a)), sq (‖z a‖)]
      have h6 : 0 < ‖z a‖ ^ 2 := pow_pos hzpos 2
      have h4 : inner ℝ (x a p) (z a) < 0 := by linarith
      rw [hxinner] at h4
      intro hpos
      have : 0 < u⁻¹ * inner ℝ (p - centroid (clu A d a)) (z a) := mul_pos (inv_pos.mpr hu) hpos
      linarith
  -- the second-scale partition
  set I₂ : Finset (ℝ² × Bool) := Kf ×ˢ Finset.univ with hI₂
  have hI₂card : (I₂.card : ℝ) = 2 * m := by
    rw [hI₂, Finset.card_product, Finset.card_univ, Fintype.card_bool, hm_def]
    push_cast; ring
  have hF_sub : ∀ i ∈ I₂, half A d z i ⊆ A := fun i _ =>
    (half_subset A d z i).trans (clu_subset A d i.1)
  have hF_cov : ∀ p ∈ A, ∃ i ∈ I₂, p ∈ half A d z i := by
    intro p hp
    obtain ⟨a, ha, hpa⟩ := hcov p hp
    exact ⟨_, Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, mem_half_self hpa⟩
  have hF_ne : ∀ i ∈ I₂, (half A d z i).Nonempty := by
    rintro ⟨a, b⟩ hi
    exact hhalf_ne a (Finset.mem_product.mp hi).1 b
  have hcsep : ∀ a ∈ Kf, ∀ b ∈ Kf, a ≠ b → ∀ p ∈ clu A d a, ∀ q ∈ clu A d b,
      2 * d / 3 < dist p q := fun a ha b hb hab p hp q hq => clu_sep hsep hrad hη6 ha hb hab hp hq
  have hu_small : u ≤ 2 * d / 13 := by linarith
  -- sizes of halves
  have hhalf_low : ∀ i ∈ I₂, n ≤ 2 * m * ((half A d z i).card + κ * n) := by
    intro i hi
    have hρin : 2 * η * u ≤ ζ * u / 2 := by linarith [mul_le_mul_of_nonneg_right hηζ' hu.le]
    have hρout : ζ * u / 2 < u * (2 * ζ - 2 * η) := by
      linarith [mul_le_mul_of_nonneg_right hηζ' hu.le, mul_pos hζ hu]
    have hρclu : ζ * u / 2 < 2 * d / 3 := by linarith [mul_le_mul_of_nonneg_right hζ1 hu.le]
    have := card_piece_lower_aux hdisc I₂ (half A d z) hF_sub hF_cov hF_ne
      (ρ := ζ * u / 2) (by have := mul_pos hζ hu; linarith)
      (fun i hi y hy q hq => by
        obtain ⟨a, b⟩ := i
        have ha := (Finset.mem_product.mp hi).1
        have h1 := dist_le_diam_finset hq hy
        have h2 := hhalf_diam a ha b
        linarith)
      (fun i hi y hy q hqA hqi => by
        obtain ⟨a, b⟩ := i
        have ha := (Finset.mem_product.mp hi).1
        have hyc : y ∈ clu A d a := half_subset A d z (a, b) hy
        obtain ⟨a', ha', hqa'⟩ := hcov q hqA
        by_cases haa : a' = a
        · rw [haa] at hqa'
          have hq' := mem_half_self (z := z) hqa'
          have hqb : q ∈ half A d z (a, !b) := by
            cases b <;> cases ht : decide (0 < inner ℝ (q - centroid (clu A d a)) (z a)) <;>
              rw [ht] at hq' <;> first | exact absurd hq' hqi | exact hq'
          cases b with
          | true =>
            have := hhalf_sep a ha y hy q hqb
            rw [dist_comm] at this
            linarith
          | false =>
            have := hhalf_sep a ha q hqb y hy
            linarith
        · have := hcsep a' ha' a ha haa q hqa' y hyc
          linarith) hi
    rw [hI₂card] at this
    exact this
  -- total half diameter
  set w : ℝ := ∑ i ∈ I₂, Metric.diam (half A d z i : Set ℝ²) with hw_def
  have hhalf_big : ∀ i ∈ I₂, 1 < (half A d z i).card := by
    intro i hi
    have h1 := hhalf_low i hi
    have h3 : 2 * m * (κ * n) ≤ n / 2 := by linarith [mul_le_mul_of_nonneg_right hmκ hn0.le]
    have h4 : n ≤ 2 * m * (half A d z i).card + n / 2 := by linarith
    have h5 : (2 : ℝ) ≤ (half A d z i).card := by
      by_contra hc
      push Not at hc
      have : 2 * m * (half A d z i).card < 2 * m * 2 := mul_lt_mul_of_pos_left hc (by linarith)
      linarith
    exact_mod_cast (show (1 : ℝ) < (half A d z i).card by linarith)
  have hi₁ : (a₁, true) ∈ I₂ := Finset.mem_product.mpr ⟨ha₁, Finset.mem_univ _⟩
  have hw_pos : 0 < w :=
    lt_of_lt_of_le (diam_pos_of_one_lt_card (hhalf_big _ hi₁))
      (Finset.single_le_sum (f := fun i => Metric.diam (half A d z i : Set ℝ²))
        (fun _ _ => Metric.diam_nonneg) hi₁)
  have hw_le : w ≤ 2 * m * (2 * η * u) := by
    rw [hw_def]
    calc ∑ i ∈ I₂, Metric.diam (half A d z i : Set ℝ²) ≤ ∑ _i ∈ I₂, 2 * η * u :=
          Finset.sum_le_sum fun i hi => by
            obtain ⟨a, b⟩ := i
            exact hhalf_diam a (Finset.mem_product.mp hi).1 b
      _ = 2 * m * (2 * η * u) := by rw [Finset.sum_const, nsmul_eq_mul, hI₂card]
  have hw4 : 2 * m * (2 * η * u) ≤ ζ * u := by linarith [mul_le_mul_of_nonneg_right hmηζ hu.le]
  have hwu : w ≤ u := by linarith [mul_le_mul_of_nonneg_right hζ1 hu.le]
  have hw1 : w ≤ 1 := by linarith
  have hF_diam : ∀ i ∈ I₂, Metric.diam (half A d z i : Set ℝ²) ≤ w := fun i hi =>
    Finset.single_le_sum (f := fun i => Metric.diam (half A d z i : Set ℝ²))
      (fun _ _ => Metric.diam_nonneg) hi
  have hF_sep : ∀ i ∈ I₂, ∀ i' ∈ I₂, half A d z i ≠ half A d z i' →
      ∀ p ∈ half A d z i, ∀ q ∈ half A d z i', w < dist p q := by
    rintro ⟨a, b⟩ hi ⟨a', b'⟩ hi' hne' p hp q hq
    have ha := (Finset.mem_product.mp hi).1
    have ha' := (Finset.mem_product.mp hi').1
    by_cases haa : a = a'
    · subst haa
      have hbb : b ≠ b' := fun h => hne' (by rw [h])
      cases b <;> cases b'
      · exact absurd rfl hbb
      · have := hhalf_sep a ha q hq p hp
        rw [dist_comm] at this
        linarith [mul_le_mul_of_nonneg_right hηζ' hu.le, mul_pos hζ hu]
      · have := hhalf_sep a ha p hp q hq
        linarith [mul_le_mul_of_nonneg_right hηζ' hu.le, mul_pos hζ hu]
      · exact absurd rfl hbb
    · have := hcsep a ha a' ha' haa p (half_subset A d z (a, b) hp) q (half_subset A d z (a', b') hq)
      linarith
  -- a half of large diameter
  obtain ⟨i₀, hi₀, hi₀big⟩ : ∃ i ∈ I₂, w / (2 * m) ≤ Metric.diam (half A d z i : Set ℝ²) := by
    have hsum_eq : (I₂.card : ℝ) * (w / (2 * m)) = w := by rw [hI₂card]; field_simp
    exact Finset.exists_le_of_sum_le (f := fun _ => w / (2 * m))
      (g := fun i => Metric.diam (half A d z i : Set ℝ²)) ⟨_, hi₁⟩
      (by rw [Finset.sum_const, nsmul_eq_mul, hsum_eq])
  obtain ⟨a₀, b₀⟩ := i₀
  have ha₀ : a₀ ∈ Kf := (Finset.mem_product.mp hi₀).1
  set Y := half A d z (a₀, b₀) with hY_def
  obtain ⟨p, hp, p', hp', hpp'⟩ := exists_pair_diam (hF_ne _ hi₀)
  -- the two applications of Lemma 2.4
  have hbU : I₂.biUnion (half A d z) = A := by
    ext q
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hq⟩; exact hF_sub i hi hq
    · intro hq; exact hF_cov q hq
  have hk0 : 0 ≤ κ * n := mul_nonneg hκ0 hn0.le
  have app1 := width_finset A hA hsum hdiam hk0 hdisc I₂ (half A d z) hF_sub hF_cov hF_ne
    hw_pos hw1 hF_diam hF_sep I₂ (Finset.Subset.refl _) (by rw [hbU, hdiam])
    (fun x _ z' hz hzU => absurd (by rw [hbU]; exact hz) hzU) hi₀ hp hp'
  rw [hbU, (sum_eq_zero_iff_centroid hA).mp hsum, sub_zero] at app1
  set J : Finset (ℝ² × Bool) := {a₀} ×ˢ Finset.univ with hJ_def
  have hJsub : J ⊆ I₂ := Finset.product_subset_product (Finset.singleton_subset_iff.mpr ha₀)
    (Finset.Subset.refl _)
  have hJU : J.biUnion (half A d z) = clu A d a₀ := by
    ext q
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨a', b'⟩, hi, hq⟩
      obtain ⟨hi1, _⟩ := Finset.mem_product.mp hi
      have ha' : a' = a₀ := Finset.mem_singleton.mp hi1
      rw [ha'] at hq
      exact half_subset A d z (a₀, b') hq
    · intro hq
      exact ⟨_, Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩,
        mem_half_self hq⟩
  have hi₀J : (a₀, b₀) ∈ J := Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩
  have app2 := width_finset A hA hsum hdiam hk0 hdisc I₂ (half A d z) hF_sub hF_cov hF_ne
    hw_pos hwu hF_diam hF_sep J hJsub (by rw [hJU]; exact hdu a₀ ha₀)
    (fun y hy z' hz hzU => by
      rw [hJU] at hy hzU
      obtain ⟨a', ha', hza'⟩ := hcov z' hz
      have haa : a' ≠ a₀ := fun h => hzU (h ▸ hza')
      have := hcsep a' ha' a₀ ha₀ haa z' hza' y hy
      rw [dist_comm] at this
      linarith) hi₀J hp hp'
  rw [hJU] at app2
  -- constants
  have hYlow : n / (4 * m) ≤ (Y.card : ℝ) := by
    have h1 := hhalf_low _ hi₀
    have h3 : 2 * m * (κ * n) ≤ n / 2 := by linarith [mul_le_mul_of_nonneg_right hmκ hn0.le]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * m)]
    linarith
  have hC : (8 * (I₂.card : ℝ) + 1) * (κ * n / n) / ((Y.card : ℝ) / n) ≤
      4 * m * (16 * m + 1) * κ := by
    have hκn : κ * n / n = κ := by field_simp
    rw [hI₂card, hκn]
    have hYn : 1 / (4 * m) ≤ (Y.card : ℝ) / n := by
      rw [le_div_iff₀ hn0]
      calc 1 / (4 * m) * n = n / (4 * m) := by ring
        _ ≤ _ := hYlow
    rw [div_le_iff₀ (lt_of_lt_of_le (by apply div_pos one_pos; linarith) hYn)]
    calc (8 * (2 * m) + 1) * κ = 4 * m * (16 * m + 1) * κ * (1 / (4 * m)) := by field_simp; ring
      _ ≤ 4 * m * (16 * m + 1) * κ * ((Y.card : ℝ) / n) :=
          mul_le_mul_of_nonneg_left hYn (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hκ0)
  set C : ℝ := 4 * m * (16 * m + 1) * κ with hC_def
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hκ0
  have hcon1 := le_trans app1 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC zero_le_one) hw_pos.le)
  have hcon2 := le_trans app2 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hu.le) hw_pos.le)
  -- the direction e
  set e : ℝ² := w⁻¹ • (p - p') with he_def
  have hpp_le : dist p p' ≤ w := hpp' ▸ hF_diam _ hi₀
  have hpp_ge : w / (2 * m) ≤ dist p p' := hpp' ▸ hi₀big
  have he_norm : ‖e‖ = dist p p' / w := by
    rw [he_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), ← dist_eq_norm,
      inv_mul_eq_div]
  have hcY : dist (centroid Y) a₀ ≤ η :=
    dist_centroid_le (hF_ne _ hi₀) fun q hq => (hrad a₀ ha₀ q (half_subset A d z (a₀, b₀) hq)).le
  have hcYs : dist (u⁻¹ • (centroid Y - centroid (clu A d a₀))) (σ a₀ b₀) ≤ η := by
    have hYne := hF_ne _ hi₀
    have heq : u⁻¹ • (centroid Y - centroid (clu A d a₀)) =
        ((Y.card : ℝ)⁻¹) • ∑ q ∈ Y, x a₀ q := by
      simp only [hx_def]
      rw [centroid_sub_eq_avg hYne, smul_comm, Finset.smul_sum]
    rw [heq]
    exact dist_avg_le hYne (x a₀) fun q hq => (hclass a₀ ha₀ b₀ q hq).le
  refine ⟨a₀, ha₀, e, ?_, ?_, ?_, ?_⟩
  · rw [he_norm, le_div_iff₀ hw_pos]
    calc 1 / (2 * m) * w = w / (2 * m) := by ring
      _ ≤ dist p p' := hpp_ge
  · rw [he_norm, div_le_one hw_pos]; exact hpp_le
  · -- |⟪e, a₀⟫| ≤ C + η
    have h1 : |inner ℝ e (centroid Y)| ≤ C := by
      rw [he_def, real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.mpr hw_pos.le),
        inv_mul_le_iff₀ hw_pos]
      linarith
    have h2 : |inner ℝ e (a₀ - centroid Y)| ≤ η := by
      have := abs_real_inner_le_norm e (a₀ - centroid Y)
      rw [← dist_eq_norm, dist_comm] at this
      have h3 : ‖e‖ ≤ 1 := by rw [he_norm, div_le_one hw_pos]; exact hpp_le
      calc _ ≤ ‖e‖ * dist (centroid Y) a₀ := this
        _ ≤ 1 * η := mul_le_mul h3 hcY dist_nonneg zero_le_one
        _ = η := one_mul η
    have h4 : inner ℝ e a₀ = inner ℝ e (centroid Y) + inner ℝ e (a₀ - centroid Y) := by
      rw [inner_sub_right]; ring
    rw [h4]
    calc |inner ℝ e (centroid Y) + inner ℝ e (a₀ - centroid Y)|
        ≤ |inner ℝ e (centroid Y)| + |inner ℝ e (a₀ - centroid Y)| := abs_add_le _ _
      _ ≤ C + η := add_le_add h1 h2
  · -- |⟪e, z a₀⟫| ≤ C + η
    set v : ℝ² := u⁻¹ • (centroid Y - centroid (clu A d a₀)) with hv_def
    have h1 : |inner ℝ e v| ≤ C := by
      rw [he_def, hv_def, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hw_pos.le), abs_of_nonneg (inv_nonneg.mpr hu.le)]
      rw [inv_mul_le_iff₀ hw_pos, inv_mul_le_iff₀ hu]
      linarith
    have h2 : |inner ℝ e (σ a₀ b₀ - v)| ≤ η := by
      have := abs_real_inner_le_norm e (σ a₀ b₀ - v)
      rw [← dist_eq_norm, dist_comm] at this
      have h3 : ‖e‖ ≤ 1 := by rw [he_norm, div_le_one hw_pos]; exact hpp_le
      calc _ ≤ ‖e‖ * dist v (σ a₀ b₀) := this
        _ ≤ 1 * η := mul_le_mul h3 hcYs dist_nonneg zero_le_one
        _ = η := one_mul η
    have h4 : |inner ℝ e (z a₀)| = |inner ℝ e (σ a₀ b₀)| := by
      cases b₀
      · simp only [hσ_def, Bool.false_eq_true, ↓reduceIte, inner_neg_right, abs_neg]
      · simp only [hσ_def, ↓reduceIte]
    have h5 : inner ℝ e (σ a₀ b₀) = inner ℝ e v + inner ℝ e (σ a₀ b₀ - v) := by
      rw [inner_sub_right]; ring
    rw [h4, h5]
    calc |inner ℝ e v + inner ℝ e (σ a₀ b₀ - v)|
        ≤ |inner ℝ e v| + |inner ℝ e (σ a₀ b₀ - v)| := abs_add_le _ _
      _ ≤ C + η := add_le_add h1 h2

end Erdos655.PTS
