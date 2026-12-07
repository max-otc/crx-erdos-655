module

public import Erdos655.Basic

@[expose] public section

open Filter Finset EuclideanGeometry MeasureTheory

namespace Erdos655.PTS

/-!
# Pham–Tran–Shen (arXiv:2612.00068v1) — Lemmas 2.1–2.4

Self-contained formalization of the measure-theoretic and geometric core of
Pham–Tran–Shen, *When does an n-point set look like a regular n-gon?* (2026).
-/

/-- Squared-distance CDF `F_p(t) = μ(B̄(p, √t))` for `t ≥ 0` (and `0` for `t < 0`). -/
noncomputable def sqDistCDF (μ : Measure ℝ²) (p : ℝ²) (t : ℝ) : ℝ :=
  if t < 0 then 0 else (μ (Metric.closedBall p (Real.sqrt t))).toReal

/-- Disk-mass discrepancy `ε(μ)` on a support set `S`:
supremum of `|μ(B̄(p, r)) - μ(B̄(q, r))|` over `p, q ∈ S` and `r ≥ 0`. -/
noncomputable def diskDiscrep (μ : Measure ℝ²) (S : Set ℝ²) : ℝ :=
  sSup {d : ℝ | ∃ p ∈ S, ∃ q ∈ S, ∃ r ≥ 0,
    d = |(μ (Metric.closedBall p r)).toReal - (μ (Metric.closedBall q r)).toReal|}

/-- Largest atom mass `α(μ) = sup_{p ∈ ℝ²} μ({p})`. -/
noncomputable def maxAtom (μ : Measure ℝ²) : ℝ :=
  sSup {m : ℝ | ∃ p : ℝ², m = (μ {p}).toReal}

/-- Small-disk mass `Q(μ, S, ρ) = sup_{p ∈ S} μ(B̄(p, ρ))`. -/
noncomputable def smallDiskMass (μ : Measure ℝ²) (S : Set ℝ²) (ρ : ℝ) : ℝ :=
  sSup {m : ℝ | ∃ p ∈ S, m = (μ (Metric.closedBall p ρ)).toReal}

/-- Barycenter of a subset `T ⊆ ℝ²` with respect to `μ`: `(1 / μ(T)) ∫_T z dμ(z)`. -/
noncomputable def barycenter (μ : Measure ℝ²) (T : Set ℝ²) : ℝ² :=
  ((μ T).toReal)⁻¹ • ∫ z in T, z ∂μ

/-- A normalized probability measure on `ℝ²` supported on a compact set `S` of diameter `1`
with barycenter `0`. -/
structure NormalizedMeasure where
  μ : Measure ℝ²
  hprob : IsProbabilityMeasure μ
  S : Set ℝ²
  hS_compact : IsCompact S
  hS_ne : S.Nonempty
  hS_diam : Metric.diam S = 1
  hS_supp : μ Sᶜ = 0
  hS_min : ∀ p ∈ S, ∀ r > 0, 0 < μ (Metric.ball p r)
  hbary : ∫ z, z ∂μ = 0

lemma NormalizedMeasure.subset_closedBall_one (M : NormalizedMeasure) :
    M.S ⊆ Metric.closedBall (0 : ℝ²) 1 := by
  haveI := M.hprob
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  -- p = ∫ (p - z) dμ(z), and for z ∈ S we have ‖p - z‖ ≤ diam S = 1
  have hint_id : Integrable (fun z : ℝ² => z) M.μ := by
    have hbdd : ∀ᵐ z ∂M.μ, ‖z‖ ≤ ‖p‖ + 1 := by
      have hae : ∀ᵐ z ∂M.μ, z ∈ M.S := by
        rw [ae_iff]; exact M.hS_supp
      filter_upwards [hae] with z hz
      have hd : dist p z ≤ 1 := by
        rw [← M.hS_diam]
        exact Metric.dist_le_diam_of_mem M.hS_compact.isBounded hp hz
      have htri : ‖z‖ ≤ ‖p‖ + ‖p - z‖ := by
        have hzeq : z = p - (p - z) := by abel
        calc ‖z‖ = ‖p - (p - z)‖ := congrArg norm hzeq
          _ ≤ ‖p‖ + ‖p - z‖ := norm_sub_le _ _
      rw [← dist_eq_norm] at htri
      linarith
    exact Integrable.of_bound (continuous_id.aestronglyMeasurable) (‖p‖ + 1) hbdd
  have hp_eq : p = ∫ z, (p - z) ∂M.μ := by
    rw [integral_sub (integrable_const p) hint_id, integral_const, probReal_univ, one_smul, M.hbary, sub_zero]
  rw [hp_eq]
  calc ‖∫ z, (p - z) ∂M.μ‖
      ≤ ∫ z, ‖p - z‖ ∂M.μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _z, (1 : ℝ) ∂M.μ := by
        apply integral_mono_ae
        · exact ((integrable_const p).sub hint_id).norm
        · exact integrable_const 1
        · have hae : ∀ᵐ z ∂M.μ, z ∈ M.S := by rw [ae_iff]; exact M.hS_supp
          filter_upwards [hae] with z hz
          rw [← dist_eq_norm, ← M.hS_diam]
          exact Metric.dist_le_diam_of_mem M.hS_compact.isBounded hp hz
    _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

lemma diskDiscrep_bddAbove (μ : Measure ℝ²) [IsFiniteMeasure μ] (S : Set ℝ²) :
    BddAbove {d : ℝ | ∃ p ∈ S, ∃ q ∈ S, ∃ r ≥ 0,
      d = |(μ (Metric.closedBall p r)).toReal - (μ (Metric.closedBall q r)).toReal|} := by
  refine ⟨2 * (μ Set.univ).toReal, ?_⟩
  rintro d ⟨p, _, q, _, r, _, rfl⟩
  have h1 : (μ (Metric.closedBall p r)).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
  have h2 : (μ (Metric.closedBall q r)).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
  have hnn1 : 0 ≤ (μ (Metric.closedBall p r)).toReal := ENNReal.toReal_nonneg
  have hnn2 : 0 ≤ (μ (Metric.closedBall q r)).toReal := ENNReal.toReal_nonneg
  rw [abs_le]
  constructor <;> linarith

lemma diskDiscrep_nonneg (μ : Measure ℝ²) [IsFiniteMeasure μ] {S : Set ℝ²} (hne : S.Nonempty) :
    0 ≤ diskDiscrep μ S := by
  obtain ⟨p, hp⟩ := hne
  exact le_csSup (diskDiscrep_bddAbove μ S) ⟨p, hp, p, hp, 0, le_rfl, by simp⟩

lemma abs_closedBall_sub_le_diskDiscrep (μ : Measure ℝ²) [IsFiniteMeasure μ] {S : Set ℝ²}
    {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S) {r : ℝ} (hr : 0 ≤ r) :
    |(μ (Metric.closedBall p r)).toReal - (μ (Metric.closedBall q r)).toReal| ≤ diskDiscrep μ S :=
  le_csSup (diskDiscrep_bddAbove μ S) ⟨p, hp, q, hq, r, hr, rfl⟩

lemma abs_ball_sub_le_diskDiscrep (μ : Measure ℝ²) [IsFiniteMeasure μ] {S : Set ℝ²}
    {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S) {r : ℝ} (hr : 0 ≤ r) :
    |(μ (Metric.ball p r)).toReal - (μ (Metric.ball q r)).toReal| ≤ diskDiscrep μ S := by
  by_cases hr0 : r = 0
  · subst hr0; simp [diskDiscrep_nonneg μ ⟨p, hp⟩]
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  -- Express Metric.ball x r as monotone union ⋃ k : ℕ, closedBall x (r * (k / (k + 1)))
  let ρ : ℕ → ℝ := fun k => r * ((k : ℝ) / ((k : ℝ) + 1))
  have hρ_mono : Monotone ρ := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hrpos)
    have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ ha hb]
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith
  have hρ_nn : ∀ k, 0 ≤ ρ k := fun k => by positivity
  have hball_eq : ∀ x : ℝ², Metric.ball x r = ⋃ k : ℕ, Metric.closedBall x (ρ k) := by
    intro x; ext y
    simp only [Metric.mem_ball, Set.mem_iUnion, Metric.mem_closedBall]
    constructor
    · intro hlt
      have hgap : 0 < r - dist y x := by linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (r / (r - dist y x))
      refine ⟨k, ?_⟩
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : r < (k : ℝ) * (r - dist y x) := (div_lt_iff₀ hgap).mp hk
      have h2 : dist y x * ((k : ℝ) + 1) ≤ r * (k : ℝ) := by nlinarith [dist_nonneg (x := y) (y := x)]
      have : dist y x ≤ r * ((k : ℝ) / ((k : ℝ) + 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hk1]; linarith
      exact this
    · rintro ⟨k, hle⟩
      have hlt1 : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      exact lt_of_le_of_lt hle (by nlinarith)
  have htend : ∀ x : ℝ²,
      Tendsto (fun k => (μ (Metric.closedBall x (ρ k))).toReal) atTop (nhds (μ (Metric.ball x r)).toReal) := by
    intro x
    have hm : Monotone (fun k => Metric.closedBall x (ρ k)) :=
      fun a b hab => Metric.closedBall_subset_closedBall (hρ_mono hab)
    have h1 := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hm
    rw [← hball_eq x] at h1
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h1
  have hdiff_tend : Tendsto (fun k => |(μ (Metric.closedBall p (ρ k))).toReal -
        (μ (Metric.closedBall q (ρ k))).toReal|) atTop
      (nhds |(μ (Metric.ball p r)).toReal - (μ (Metric.ball q r)).toReal|) :=
    ((htend p).sub (htend q)).abs
  exact le_of_tendsto hdiff_tend (Eventually.of_forall fun k =>
    abs_closedBall_sub_le_diskDiscrep μ hp hq (hρ_nn k))

/-! ### Lemma 2.2: Radial concentration -/

lemma NormalizedMeasure.integrable_id (M : NormalizedMeasure) :
    Integrable (fun z : ℝ² => z) M.μ := by
  haveI := M.hprob
  refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
  have hae : ∀ᵐ z ∂M.μ, z ∈ M.S := by rw [ae_iff]; exact M.hS_supp
  filter_upwards [hae] with z hz
  have h1 := M.subset_closedBall_one hz
  simpa [Metric.mem_closedBall, dist_zero_right] using h1

lemma NormalizedMeasure.integrable_norm_sq (M : NormalizedMeasure) :
    Integrable (fun z : ℝ² => ‖z‖ ^ 2) M.μ := by
  haveI := M.hprob
  refine Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable 1 ?_
  have hae : ∀ᵐ z ∂M.μ, z ∈ M.S := by rw [ae_iff]; exact M.hS_supp
  filter_upwards [hae] with z hz
  have h1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using M.subset_closedBall_one hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg z]

/-- Parallel-axis identity for `M`: `∫ ‖p - z‖² dμ = ‖p‖² + ∫ ‖z‖² dμ`. -/
lemma NormalizedMeasure.integral_dist_sq (M : NormalizedMeasure) (p : ℝ²) :
    ∫ z, ‖p - z‖ ^ 2 ∂M.μ = ‖p‖ ^ 2 + ∫ z, ‖z‖ ^ 2 ∂M.μ := by
  haveI := M.hprob
  have hexp : ∀ z : ℝ², ‖p - z‖ ^ 2 = ‖p‖ ^ 2 - 2 * inner ℝ p z + ‖z‖ ^ 2 := by
    intro z
    rw [norm_sub_sq_real]
  simp_rw [hexp]
  have hint_in : Integrable (fun z : ℝ² => inner ℝ p z) M.μ :=
    (innerSL ℝ p).integrable_comp M.integrable_id
  have hint_in_val : ∫ z, inner ℝ p z ∂M.μ = 0 := by
    rw [show (fun z : ℝ² => inner ℝ p z) = fun z => (innerSL ℝ p) z from rfl,
      ContinuousLinearMap.integral_comp_comm _ M.integrable_id, M.hbary, map_zero]
  have hint1 : Integrable (fun z : ℝ² => ‖p‖ ^ 2 - 2 * inner ℝ p z) M.μ :=
    (integrable_const _).sub (hint_in.const_mul 2)
  have hint2 : Integrable (fun z : ℝ² => 2 * inner ℝ p z) M.μ := hint_in.const_mul 2
  rw [integral_add hint1 M.integrable_norm_sq,
    integral_sub (integrable_const _) hint2,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, hint_in_val, mul_zero, sub_zero]

/-- Layer-cake formula on `[0, 1]` for `p ∈ M.S`:
`∫ ‖p - z‖² dμ = ∫ t in Ioo 0 1, (1 - (μ (closedBall p √t)).toReal)`. -/
lemma NormalizedMeasure.integral_dist_sq_eq_layerCake (M : NormalizedMeasure) {p : ℝ²} (hp : p ∈ M.S) :
    ∫ z, ‖p - z‖ ^ 2 ∂M.μ =
      ∫ t in Set.Ioo (0 : ℝ) 1, (1 - (M.μ (Metric.closedBall p (Real.sqrt t))).toReal) := by
  haveI := M.hprob
  -- Use Fubini on `M.μ.prod (volume.restrict (Ioo 0 1))` for indicator of `{ (z, t) | t < ‖p - z‖² }`
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let A : Set (ℝ² × ℝ) := {zt | zt.2 < ‖p - zt.1‖ ^ 2}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_snd ((continuous_const.sub continuous_id).norm.pow 2 |>.measurable.comp measurable_fst)
  let f : ℝ² × ℝ → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hf_int : Integrable f (M.μ.prod ν) := by
    refine Integrable.indicator (integrable_const 1) hA_meas
  have hswap := MeasureTheory.integral_integral_swap (f := fun z t => f (z, t)) hf_int
  -- Left side: for z ∈ M.S, ∫ t in Ioo 0 1, indicator (t < ‖p - z‖²) = ‖p - z‖²
  have hL : ∫ z, ∫ t, f (z, t) ∂ν ∂M.μ = ∫ z, ‖p - z‖ ^ 2 ∂M.μ := by
    apply integral_congr_ae
    have hae : ∀ᵐ z ∂M.μ, z ∈ M.S := by rw [ae_iff]; exact M.hS_supp
    filter_upwards [hae] with z hz
    have hd_le : ‖p - z‖ ^ 2 ≤ 1 := by
      have hd : dist p z ≤ 1 := by
        rw [← M.hS_diam]; exact Metric.dist_le_diam_of_mem M.hS_compact.isBounded hp hz
      rw [dist_eq_norm] at hd
      nlinarith [norm_nonneg (p - z)]
    have hset : {t : ℝ | (z, t) ∈ A} ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (‖p - z‖ ^ 2) := by
      ext t; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_lt_of_le h2 hd_le⟩
    have hfun : (fun t => f (z, t)) = (Set.Iio (‖p - z‖ ^ 2)).indicator (fun _ => (1 : ℝ)) := by
      ext t; simp [f, A, Set.indicator]
    rw [hfun, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Set.Iio (‖p - z‖ ^ 2) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (‖p - z‖ ^ 2) by
        simpa [A, Set.Iio] using hset,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (sq_nonneg _), sub_zero]
  -- Right side: for t ∈ (0, 1), ∫ z, indicator (t < ‖p - z‖²) dμ = 1 - (μ (closedBall p √t)).toReal
  have hR : ∫ t, ∫ z, f (z, t) ∂M.μ ∂ν =
      ∫ t in Set.Ioo (0 : ℝ) 1, (1 - (M.μ (Metric.closedBall p (Real.sqrt t))).toReal) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    have hfun : (fun z => f (z, t)) = (Metric.closedBall p (Real.sqrt t))ᶜ.indicator (fun _ => (1 : ℝ)) := by
      ext z
      have hiff : (z, t) ∈ A ↔ z ∈ (Metric.closedBall p (Real.sqrt t))ᶜ := by
        simp only [A, Set.mem_ofPred_eq, Set.mem_compl_iff, Metric.mem_closedBall, not_le,
          dist_eq_norm, norm_sub_rev z p]
        constructor
        · intro h
          have hsq : Real.sqrt t ^ 2 < ‖p - z‖ ^ 2 := by rw [Real.sq_sqrt (le_of_lt ht.1)]; exact h
          nlinarith [Real.sqrt_nonneg t, norm_nonneg (p - z)]
        · intro h
          have hsq : Real.sqrt t ^ 2 < ‖p - z‖ ^ 2 := by nlinarith [Real.sqrt_nonneg t, norm_nonneg (p - z)]
          rwa [Real.sq_sqrt (le_of_lt ht.1)] at hsq
      simp [f, Set.indicator, hiff]
    rw [hfun, integral_indicator Metric.isClosed_closedBall.measurableSet.compl,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      measure_compl Metric.isClosed_closedBall.measurableSet (measure_ne_top M.μ _),
      measure_univ, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [← hL, hswap, hR]

/-- Pairwise form of Lemma 2.2: `|‖p‖² - ‖q‖²| ≤ ε` for `p, q ∈ S`. -/
lemma NormalizedMeasure.abs_sq_norm_sub_sq_norm_le (M : NormalizedMeasure) {p q : ℝ²}
    (hp : p ∈ M.S) (hq : q ∈ M.S) :
    |‖p‖ ^ 2 - ‖q‖ ^ 2| ≤ diskDiscrep M.μ M.S := by
  haveI := M.hprob
  have hdiff : ‖p‖ ^ 2 - ‖q‖ ^ 2 =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        ((M.μ (Metric.closedBall q (Real.sqrt t))).toReal -
         (M.μ (Metric.closedBall p (Real.sqrt t))).toReal) := by
    have hp1 := M.integral_dist_sq p
    have hq1 := M.integral_dist_sq q
    rw [M.integral_dist_sq_eq_layerCake hp] at hp1
    rw [M.integral_dist_sq_eq_layerCake hq] at hq1
    have hint : ∀ x : ℝ², IntegrableOn (fun t : ℝ => 1 - (M.μ (Metric.closedBall x (Real.sqrt t))).toReal)
        (Set.Ioo 0 1) volume := by
      intro x
      have hm : Antitone (fun t : ℝ => 1 - (M.μ (Metric.closedBall x (Real.sqrt t))).toReal) := by
        intro a b hab
        have hsub : Metric.closedBall x (Real.sqrt a) ⊆ Metric.closedBall x (Real.sqrt b) :=
          Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt hab)
        have hle := ENNReal.toReal_mono (measure_ne_top M.μ _) (measure_mono hsub)
        linarith
      refine IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hm.measurable.aestronglyMeasurable 2 ?_
      filter_upwards with t
      have h1 : 0 ≤ (M.μ (Metric.closedBall x (Real.sqrt t))).toReal := ENNReal.toReal_nonneg
      have h2 : (M.μ (Metric.closedBall x (Real.sqrt t))).toReal ≤ 1 := by
        simpa [measure_univ] using ENNReal.toReal_mono (measure_ne_top M.μ _) (measure_mono (Set.subset_univ _))
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have hsub_int := (integral_sub (hint p) (hint q)).symm
    have heq : (fun t : ℝ => (1 - (M.μ (Metric.closedBall p (Real.sqrt t))).toReal) -
          (1 - (M.μ (Metric.closedBall q (Real.sqrt t))).toReal)) =
        (fun t : ℝ => (M.μ (Metric.closedBall q (Real.sqrt t))).toReal -
          (M.μ (Metric.closedBall p (Real.sqrt t))).toReal) := by ext t; ring
    rw [heq] at hsub_int
    linarith
  rw [hdiff]
  calc |∫ t in Set.Ioo (0 : ℝ) 1,
          ((M.μ (Metric.closedBall q (Real.sqrt t))).toReal -
           (M.μ (Metric.closedBall p (Real.sqrt t))).toReal)|
      ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
          |(M.μ (Metric.closedBall q (Real.sqrt t))).toReal -
           (M.μ (Metric.closedBall p (Real.sqrt t))).toReal| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _t in Set.Ioo (0 : ℝ) 1, diskDiscrep M.μ M.S := by
        apply setIntegral_mono_on
        · have hm : ∀ x : ℝ², Measurable (fun t : ℝ => (M.μ (Metric.closedBall x (Real.sqrt t))).toReal) := by
            intro x
            have hmono : Monotone (fun t : ℝ => (M.μ (Metric.closedBall x (Real.sqrt t))).toReal) := by
              intro a b hab
              exact ENNReal.toReal_mono (measure_ne_top M.μ _)
                (measure_mono (Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt hab)))
            exact hmono.measurable
          refine IntegrableOn.of_bound (by simp [Real.volume_Ioo])
            ((hm q).sub (hm p)).abs.aestronglyMeasurable 2 ?_
          filter_upwards with t
          have h1 : 0 ≤ (M.μ (Metric.closedBall q (Real.sqrt t))).toReal := ENNReal.toReal_nonneg
          have h2 : (M.μ (Metric.closedBall q (Real.sqrt t))).toReal ≤ 1 := by
            simpa [measure_univ] using ENNReal.toReal_mono (measure_ne_top M.μ _) (measure_mono (Set.subset_univ _))
          have h3 : 0 ≤ (M.μ (Metric.closedBall p (Real.sqrt t))).toReal := ENNReal.toReal_nonneg
          have h4 : (M.μ (Metric.closedBall p (Real.sqrt t))).toReal ≤ 1 := by
            simpa [measure_univ] using ENNReal.toReal_mono (measure_ne_top M.μ _) (measure_mono (Set.subset_univ _))
          rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith
        · exact integrableOn_const (by simp [Real.volume_Ioo])
        · exact measurableSet_Ioo
        · intro t _
          exact abs_closedBall_sub_le_diskDiscrep M.μ hq hp (Real.sqrt_nonneg t)
    _ = diskDiscrep M.μ M.S := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by norm_num), sub_zero, one_mul]

/-- Averaged form of Lemma 2.2: `|‖p‖² - R²| ≤ ε` for `p ∈ S`. -/
lemma NormalizedMeasure.abs_sq_norm_sub_moment_le (M : NormalizedMeasure) {p : ℝ²} (hp : p ∈ M.S) :
    |‖p‖ ^ 2 - ∫ z, ‖z‖ ^ 2 ∂M.μ| ≤ diskDiscrep M.μ M.S := by
  haveI := M.hprob
  have hid : ‖p‖ ^ 2 - (∫ z, ‖z‖ ^ 2 ∂M.μ) = ∫ q, (‖p‖ ^ 2 - ‖q‖ ^ 2) ∂M.μ := by
    rw [integral_sub (integrable_const _) M.integrable_norm_sq, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hid]
  calc |∫ q, (‖p‖ ^ 2 - ‖q‖ ^ 2) ∂M.μ|
      ≤ ∫ q, |‖p‖ ^ 2 - ‖q‖ ^ 2| ∂M.μ := abs_integral_le_integral_abs
    _ ≤ ∫ _q, diskDiscrep M.μ M.S ∂M.μ := by
        apply integral_mono_ae ((integrable_const _).sub M.integrable_norm_sq).abs (integrable_const _)
        have hae : ∀ᵐ q ∂M.μ, q ∈ M.S := by rw [ae_iff]; exact M.hS_supp
        filter_upwards [hae] with q hq
        exact M.abs_sq_norm_sub_sq_norm_le hp hq
    _ = diskDiscrep M.μ M.S := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- One endpoint of a diameter has norm at least `1/2`. -/
lemma NormalizedMeasure.exists_half_le_norm (M : NormalizedMeasure) : ∃ a ∈ M.S, (1 / 2 : ℝ) ≤ ‖a‖ := by
  obtain ⟨a, ha, hmax⟩ := M.hS_compact.exists_isMaxOn M.hS_ne continuous_norm.continuousOn
  refine ⟨a, ha, ?_⟩
  by_contra hlt
  push Not at hlt
  have hdiam : Metric.diam M.S ≤ 2 * ‖a‖ := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    have hx' : ‖x‖ ≤ ‖a‖ := isMaxOn_iff.mp hmax x hx
    have hy' : ‖y‖ ≤ ‖a‖ := isMaxOn_iff.mp hmax y hy
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 * ‖a‖ := by linarith
  have h1 := M.hS_diam
  linarith

/-- Lemma 2.2 (radial concentration): for a normalized measure `M` with `ε = diskDiscrep M.μ M.S`
and `R = √(∫ ‖z‖² dμ)`, every `p ∈ M.S` satisfies `|‖p‖² - R²| ≤ ε`.
If `ε ≤ 1/16`, then `1/3 ≤ R`, `1/3 ≤ ‖p‖`, and `|‖p‖ - R| ≤ 2 ε`. -/
lemma lem_PTS_2_2 (M : NormalizedMeasure) :
    let Rsq := ∫ z, ‖z‖ ^ 2 ∂M.μ
    let R := Real.sqrt Rsq
    let ε := diskDiscrep M.μ M.S
    (∀ p ∈ M.S, |‖p‖ ^ 2 - Rsq| ≤ ε) ∧
    (ε ≤ 1 / 16 → 1 / 3 ≤ R ∧ ∀ p ∈ M.S, 1 / 3 ≤ ‖p‖ ∧ |‖p‖ - R| ≤ 2 * ε) := by
  intro Rsq R ε
  have hRsq_nn : 0 ≤ Rsq := integral_nonneg fun z => sq_nonneg ‖z‖
  have hrad : ∀ p ∈ M.S, |‖p‖ ^ 2 - Rsq| ≤ ε := fun p hp => M.abs_sq_norm_sub_moment_le hp
  refine ⟨hrad, fun hε => ?_⟩
  obtain ⟨a, ha, ha_half⟩ := M.exists_half_le_norm
  have hRsq_ge : 1 / 4 - ε ≤ Rsq := by
    have h1 := (abs_le.mp (hrad a ha)).2
    have hsq : (1 / 4 : ℝ) ≤ ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    linarith
  have hR_ge : 1 / 3 ≤ R := by
    have h1 : (1 / 3 : ℝ) ^ 2 ≤ Rsq := by norm_num; linarith
    exact (Real.le_sqrt (by norm_num) hRsq_nn).mpr h1
  have hRsq_eq : R ^ 2 = Rsq := Real.sq_sqrt hRsq_nn
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨hR_ge, fun p hp => ?_⟩
  have hp_sq_ge : 1 / 4 - 2 * ε ≤ ‖p‖ ^ 2 := by
    have h1 := (abs_le.mp (hrad p hp)).1
    linarith
  have hp_ge : 1 / 3 ≤ ‖p‖ := by
    have h1 : (1 / 3 : ℝ) ^ 2 ≤ ‖p‖ ^ 2 := by norm_num; linarith
    nlinarith [norm_nonneg p]
  refine ⟨hp_ge, ?_⟩
  have hsum : (1 / 2 : ℝ) ≤ ‖p‖ + R := by linarith
  have hfac : |‖p‖ ^ 2 - Rsq| = |‖p‖ - R| * (‖p‖ + R) := by
    have h1 : ‖p‖ ^ 2 - Rsq = (‖p‖ - R) * (‖p‖ + R) := by rw [← hRsq_eq]; ring
    rw [h1, abs_mul, abs_of_pos (show (0 : ℝ) < ‖p‖ + R by linarith)]
  have hrad_p := hrad p hp
  rw [hfac] at hrad_p
  nlinarith [mul_nonneg (abs_nonneg (‖p‖ - R)) (sub_nonneg.mpr hsum)]

/-! ### Lemma 2.3: Interval discrepancy and parallel-axis second-moment bound -/

/-- Lemma 2.3 (part 1): For `0 ≤ a₀ ≤ a₁` and `p, p' ∈ S`,
`|μ({z | ‖p - z‖² ∈ [a₀, a₁]}) - μ({z | ‖p' - z‖² ∈ [a₀, a₁]})| ≤ 2 ε`. -/
lemma lem_PTS_2_3_interval (μ : Measure ℝ²) [IsFiniteMeasure μ] {S : Set ℝ²}
    {p p' : ℝ²} (hp : p ∈ S) (hp' : p' ∈ S) {a₀ a₁ : ℝ} (ha0 : 0 ≤ a₀) (ha01 : a₀ ≤ a₁) :
    |(μ {z : ℝ² | ‖p - z‖ ^ 2 ∈ Set.Icc a₀ a₁}).toReal -
     (μ {z : ℝ² | ‖p' - z‖ ^ 2 ∈ Set.Icc a₀ a₁}).toReal| ≤ 2 * diskDiscrep μ S := by
  by_cases h0 : a₀ = 0
  · subst h0
    have hset : ∀ x : ℝ², {z : ℝ² | ‖x - z‖ ^ 2 ∈ Set.Icc (0 : ℝ) a₁} = Metric.closedBall x (Real.sqrt a₁) := by
      intro x; ext z
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, sq_nonneg, true_and, Metric.mem_closedBall,
        dist_eq_norm, norm_sub_rev z x]
      constructor
      · intro h; exact (Real.le_sqrt (norm_nonneg _) ha01).mpr h
      · intro h; have := mul_self_le_mul_self (norm_nonneg _) h
        rw [← sq, ← sq, Real.sq_sqrt ha01] at this; exact this
    rw [hset p, hset p']
    have h1 := abs_closedBall_sub_le_diskDiscrep μ hp hp' (Real.sqrt_nonneg a₁)
    linarith [diskDiscrep_nonneg μ ⟨p, hp⟩]
  · have ha0_pos : 0 < a₀ := lt_of_le_of_ne ha0 (Ne.symm h0)
    have hset : ∀ x : ℝ², {z : ℝ² | ‖x - z‖ ^ 2 ∈ Set.Icc a₀ a₁} =
        Metric.closedBall x (Real.sqrt a₁) \ Metric.ball x (Real.sqrt a₀) := by
      intro x; ext z
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_sdiff, Metric.mem_closedBall,
        Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev z x]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(Real.le_sqrt (norm_nonneg _) (le_trans ha0 ha01)).mpr h2, ?_⟩
        exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h1⟩)
      · rintro ⟨h2, h1⟩
        refine ⟨?_, ?_⟩
        · have := mul_self_le_mul_self (Real.sqrt_nonneg a₀) h1
          rwa [← sq, ← sq, Real.sq_sqrt ha0] at this
        · have := mul_self_le_mul_self (norm_nonneg _) h2
          rwa [← sq, ← sq, Real.sq_sqrt (le_trans ha0 ha01)] at this
    have hmeas_diff : ∀ x : ℝ²,
        (μ (Metric.closedBall x (Real.sqrt a₁) \ Metric.ball x (Real.sqrt a₀))).toReal =
        (μ (Metric.closedBall x (Real.sqrt a₁))).toReal - (μ (Metric.ball x (Real.sqrt a₀))).toReal := by
      intro x
      have hsub : Metric.ball x (Real.sqrt a₀) ⊆ Metric.closedBall x (Real.sqrt a₁) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt ha01))
      rw [measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet (measure_ne_top μ _),
        ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _)]
    rw [hset p, hset p', hmeas_diff p, hmeas_diff p']
    have h1 := abs_closedBall_sub_le_diskDiscrep μ hp hp' (Real.sqrt_nonneg a₁)
    have h2 := abs_ball_sub_le_diskDiscrep μ hp hp' (Real.sqrt_nonneg a₀)
    have hrearr : ((μ (Metric.closedBall p (Real.sqrt a₁))).toReal - (μ (Metric.ball p (Real.sqrt a₀))).toReal) -
        ((μ (Metric.closedBall p' (Real.sqrt a₁))).toReal - (μ (Metric.ball p' (Real.sqrt a₀))).toReal) =
        ((μ (Metric.closedBall p (Real.sqrt a₁))).toReal - (μ (Metric.closedBall p' (Real.sqrt a₁))).toReal) -
        ((μ (Metric.ball p (Real.sqrt a₀))).toReal - (μ (Metric.ball p' (Real.sqrt a₀))).toReal) := by ring
    rw [hrearr]
    exact le_trans (abs_sub _ _) (by linarith)

/-- Lemma 2.3 (part 2, parallel-axis bound (4)):
If `T ⊆ M.S` is measurable with `M.μ T > 0`, and `[a₀, a₁]` (`0 ≤ a₀ ≤ a₁`) selects `T`
from both `p, p' ∈ M.S`, then `(μ T).toReal * |‖p - c_T‖² - ‖p' - c_T‖²| ≤ 2 ε (a₁ - a₀)`. -/
lemma lem_PTS_2_3_moment (M : NormalizedMeasure) {T : Set ℝ²} (hT_meas : MeasurableSet T)
    (hT_sub : T ⊆ M.S) (hT_pos : 0 < M.μ T)
    {a₀ a₁ : ℝ} (ha0 : 0 ≤ a₀) (ha01 : a₀ ≤ a₁)
    {p p' : ℝ²} (hp : p ∈ M.S) (hp' : p' ∈ M.S)
    (hsel_p : {z ∈ M.S | ‖p - z‖ ^ 2 ∈ Set.Icc a₀ a₁} = T)
    (hsel_p' : {z ∈ M.S | ‖p' - z‖ ^ 2 ∈ Set.Icc a₀ a₁} = T) :
    (M.μ T).toReal * |‖p - barycenter M.μ T‖ ^ 2 - ‖p' - barycenter M.μ T‖ ^ 2| ≤
      2 * diskDiscrep M.μ M.S * (a₁ - a₀) := by
  haveI := M.hprob
  set cT := barycenter M.μ T
  have hμT_pos : 0 < (M.μ T).toReal := ENNReal.toReal_pos (ne_of_gt hT_pos) (measure_ne_top M.μ T)
  -- Parallel-axis identity on T: ∫ z in T, ‖x - z‖² dμ = (μ T).toReal * ‖x - cT‖² + ∫ z in T, ‖z - cT‖² dμ
  have hpar : ∀ x : ℝ², ∫ z in T, ‖x - z‖ ^ 2 ∂M.μ =
      (M.μ T).toReal * ‖x - cT‖ ^ 2 + ∫ z in T, ‖z - cT‖ ^ 2 ∂M.μ := by
    intro x
    have hint_id : IntegrableOn (fun z : ℝ² => z) T M.μ := M.integrable_id.integrableOn
    have hint_zc : IntegrableOn (fun z : ℝ² => z - cT) T M.μ := hint_id.sub (integrableOn_const (measure_lt_top M.μ T).ne)
    have hint_zc_sq : IntegrableOn (fun z : ℝ² => ‖z - cT‖ ^ 2) T M.μ := by
      have h1 : (fun z : ℝ² => ‖z - cT‖ ^ 2) = fun z => ‖z‖ ^ 2 - 2 * inner ℝ z cT + ‖cT‖ ^ 2 :=
        funext fun z => norm_sub_sq_real z cT
      rw [h1]
      have hin : IntegrableOn (fun z : ℝ² => inner ℝ z cT) T M.μ :=
        ((innerSL ℝ cT).integrable_comp hint_id).congr
          (ae_of_all _ fun z => (real_inner_comm cT z).symm)
      exact (M.integrable_norm_sq.integrableOn.sub (hin.const_mul 2)).add
        (integrableOn_const (measure_lt_top M.μ T).ne)
    have hbary_zero : ∫ z in T, (z - cT) ∂M.μ = 0 := by
      rw [integral_sub hint_id (integrableOn_const (measure_lt_top M.μ T).ne), setIntegral_const]
      simp only [cT, barycenter, Measure.real]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hμT_pos), one_smul, sub_self]
    have hexp : ∀ z : ℝ², ‖x - z‖ ^ 2 = ‖x - cT‖ ^ 2 - 2 * inner ℝ (x - cT) (z - cT) + ‖z - cT‖ ^ 2 := by
      intro z
      have : x - z = (x - cT) - (z - cT) := by abel
      rw [this, norm_sub_sq_real]
    rw [show (fun z : ℝ² => ‖x - z‖ ^ 2) = fun z =>
        ‖x - cT‖ ^ 2 - 2 * inner ℝ (x - cT) (z - cT) + ‖z - cT‖ ^ 2 from funext hexp]
    have hint_in : IntegrableOn (fun z : ℝ² => inner ℝ (x - cT) (z - cT)) T M.μ :=
      (innerSL ℝ (x - cT)).integrable_comp hint_zc
    have hint_in_val : ∫ z in T, inner ℝ (x - cT) (z - cT) ∂M.μ = 0 := by
      rw [show (fun z : ℝ² => inner ℝ (x - cT) (z - cT)) = fun z => (innerSL ℝ (x - cT)) (z - cT) from rfl,
        ContinuousLinearMap.integral_comp_comm _ hint_zc, hbary_zero, map_zero]
    have hc : IntegrableOn (fun _ : ℝ² => ‖x - cT‖ ^ 2) T M.μ :=
      integrableOn_const (measure_lt_top M.μ T).ne
    have h2in : IntegrableOn (fun z : ℝ² => 2 * inner ℝ (x - cT) (z - cT)) T M.μ := hint_in.const_mul 2
    have h12 : IntegrableOn (fun z : ℝ² => ‖x - cT‖ ^ 2 - 2 * inner ℝ (x - cT) (z - cT)) T M.μ :=
      hc.sub h2in
    rw [integral_add h12 hint_zc_sq, integral_sub hc h2in,
      setIntegral_const, Measure.real, smul_eq_mul, integral_const_mul, hint_in_val, mul_zero, sub_zero]
  -- Fubini on T × (a₀, a₁): for x ∈ {p, p'}, ∫ z in T, (a₁ - ‖x - z‖²) dμ = ∫ s in Ioo a₀ a₁, (μ {z | ‖x-z‖² ∈ [a₀, s]}).toReal
  have hfub : ∀ x : ℝ², {z ∈ M.S | ‖x - z‖ ^ 2 ∈ Set.Icc a₀ a₁} = T →
      ∫ z in T, (a₁ - ‖x - z‖ ^ 2) ∂M.μ =
        ∫ s in Set.Ioo a₀ a₁, (M.μ {z : ℝ² | ‖x - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal := by
    intro x hsel
    let μT : Measure ℝ² := M.μ.restrict T
    let ν : Measure ℝ := volume.restrict (Set.Ioo a₀ a₁)
    haveI : IsFiniteMeasure μT := ⟨by simp [μT, measure_lt_top M.μ T]⟩
    haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
    let A : Set (ℝ² × ℝ) := {zs | ‖x - zs.1‖ ^ 2 < zs.2}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt ((continuous_const.sub continuous_id).norm.pow 2 |>.measurable.comp measurable_fst) measurable_snd
    let f : ℝ² × ℝ → ℝ := A.indicator (fun _ => (1 : ℝ))
    have hf_int : Integrable f (μT.prod ν) := Integrable.indicator (integrable_const 1) hA_meas
    have hswap := MeasureTheory.integral_integral_swap (f := fun z t => f (z, t)) hf_int
    have hL : ∫ z, ∫ s, f (z, s) ∂ν ∂μT = ∫ z in T, (a₁ - ‖x - z‖ ^ 2) ∂M.μ := by
      apply setIntegral_congr_fun hT_meas
      intro z hz
      dsimp only
      have hmem_Icc : ‖x - z‖ ^ 2 ∈ Set.Icc a₀ a₁ := by
        rw [← hsel] at hz; exact hz.2
      have hfun : (fun s => f (z, s)) = (Set.Ioi (‖x - z‖ ^ 2)).indicator (fun _ => (1 : ℝ)) := by
        ext s; simp [f, A, Set.indicator]
      have hset : Set.Ioi (‖x - z‖ ^ 2) ∩ Set.Ioo a₀ a₁ = Set.Ioo (‖x - z‖ ^ 2) a₁ := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, lt_of_le_of_lt hmem_Icc.1 h1, h3⟩
      rw [hfun, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        hset, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hmem_Icc.2]
    have hR : ∫ s, ∫ z, f (z, s) ∂μT ∂ν =
        ∫ s in Set.Ioo a₀ a₁, (M.μ {z : ℝ² | ‖x - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      dsimp only
      have hfun : (fun z => f (z, s)) = ({z : ℝ² | ‖x - z‖ ^ 2 < s}).indicator (fun _ => (1 : ℝ)) := by
        ext z; simp [f, A, Set.indicator]
      have hmeas_lt : MeasurableSet {z : ℝ² | ‖x - z‖ ^ 2 < s} :=
        measurableSet_lt ((continuous_const.sub continuous_id).norm.pow 2).measurable measurable_const
      rw [hfun, integral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real]
      congr 1
      apply measure_congr
      have hae : ∀ᵐ z ∂M.μ, z ∈ M.S := by rw [ae_iff]; exact M.hS_supp
      filter_upwards [hae] with z hz
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
      apply propext
      constructor
      · rintro ⟨hlt, hzT⟩
        rw [← hsel] at hzT
        exact ⟨hzT.2.1, hlt⟩
      · rintro ⟨hge, hlt⟩
        refine ⟨hlt, ?_⟩
        rw [← hsel]
        exact ⟨hz, hge, le_of_lt (lt_trans hlt hs.2)⟩
    rw [← hL, hswap, hR]
  -- Now compare p and p' on `Ico a₀ s` (which has discrepancy ≤ 2ε, just like Icc!)
  have hIco_disc : ∀ s ∈ Set.Ioo a₀ a₁,
      |(M.μ {z : ℝ² | ‖p - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal -
       (M.μ {z : ℝ² | ‖p' - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal| ≤ 2 * diskDiscrep M.μ M.S := by
    intro s hs
    have hs_pos : 0 < s := lt_of_le_of_lt ha0 hs.1
    by_cases h0 : a₀ = 0
    · subst h0
      have hset : ∀ x : ℝ², {z : ℝ² | ‖x - z‖ ^ 2 ∈ Set.Ico (0 : ℝ) s} = Metric.ball x (Real.sqrt s) := by
        intro x; ext z
        simp only [Set.mem_ofPred_eq, Set.mem_Ico, sq_nonneg, true_and, Metric.mem_ball,
          dist_eq_norm, norm_sub_rev z x]
        constructor
        · intro h; have : ‖x - z‖ ^ 2 < Real.sqrt s ^ 2 := by rwa [Real.sq_sqrt (le_of_lt hs_pos)]
          nlinarith [norm_nonneg (x - z), Real.sqrt_nonneg s]
        · intro h; have : ‖x - z‖ ^ 2 < Real.sqrt s ^ 2 := by nlinarith [norm_nonneg (x - z), Real.sqrt_nonneg s]
          rwa [Real.sq_sqrt (le_of_lt hs_pos)] at this
      rw [hset p, hset p']
      have h1 := abs_ball_sub_le_diskDiscrep M.μ hp hp' (Real.sqrt_nonneg s)
      linarith [diskDiscrep_nonneg M.μ ⟨p, hp⟩]
    · have ha0_pos : 0 < a₀ := lt_of_le_of_ne ha0 (Ne.symm h0)
      have hset : ∀ x : ℝ², {z : ℝ² | ‖x - z‖ ^ 2 ∈ Set.Ico a₀ s} =
          Metric.ball x (Real.sqrt s) \ Metric.ball x (Real.sqrt a₀) := by
        intro x; ext z
        simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_sdiff, Metric.mem_ball, not_lt,
          dist_eq_norm, norm_sub_rev z x]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h1⟩⟩
          have : ‖x - z‖ ^ 2 < Real.sqrt s ^ 2 := by rwa [Real.sq_sqrt (le_of_lt hs_pos)]
          nlinarith [norm_nonneg (x - z), Real.sqrt_nonneg s]
        · rintro ⟨h2, h1⟩
          refine ⟨?_, ?_⟩
          · have := mul_self_le_mul_self (Real.sqrt_nonneg a₀) h1
            rwa [← sq, ← sq, Real.sq_sqrt ha0] at this
          · have : ‖x - z‖ ^ 2 < Real.sqrt s ^ 2 := by nlinarith [norm_nonneg (x - z), Real.sqrt_nonneg s]
            rwa [Real.sq_sqrt (le_of_lt hs_pos)] at this
      have hmeas_diff : ∀ x : ℝ²,
          (M.μ (Metric.ball x (Real.sqrt s) \ Metric.ball x (Real.sqrt a₀))).toReal =
          (M.μ (Metric.ball x (Real.sqrt s))).toReal - (M.μ (Metric.ball x (Real.sqrt a₀))).toReal := by
        intro x
        have hsub : Metric.ball x (Real.sqrt a₀) ⊆ Metric.ball x (Real.sqrt s) :=
          Metric.ball_subset_ball (Real.sqrt_le_sqrt (le_of_lt hs.1))
        rw [measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet (measure_ne_top M.μ _),
          ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top M.μ _)]
      rw [hset p, hset p', hmeas_diff p, hmeas_diff p']
      have h1 := abs_ball_sub_le_diskDiscrep M.μ hp hp' (Real.sqrt_nonneg s)
      have h2 := abs_ball_sub_le_diskDiscrep M.μ hp hp' (Real.sqrt_nonneg a₀)
      have hrearr : ((M.μ (Metric.ball p (Real.sqrt s))).toReal - (M.μ (Metric.ball p (Real.sqrt a₀))).toReal) -
          ((M.μ (Metric.ball p' (Real.sqrt s))).toReal - (M.μ (Metric.ball p' (Real.sqrt a₀))).toReal) =
          ((M.μ (Metric.ball p (Real.sqrt s))).toReal - (M.μ (Metric.ball p' (Real.sqrt s))).toReal) -
          ((M.μ (Metric.ball p (Real.sqrt a₀))).toReal - (M.μ (Metric.ball p' (Real.sqrt a₀))).toReal) := by ring
      rw [hrearr]
      exact le_trans (abs_sub _ _) (by linarith)
  -- Put parallel-axis + Fubini together!
  have hint_sq : ∀ x : ℝ², IntegrableOn (fun z : ℝ² => ‖x - z‖ ^ 2) T M.μ := by
    intro x
    have hexp : ∀ z : ℝ², ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x z + ‖z‖ ^ 2 := fun z => norm_sub_sq_real x z
    simp_rw [hexp]
    exact (((integrableOn_const (measure_lt_top M.μ T).ne).sub
      (((innerSL ℝ x).integrable_comp M.integrable_id.integrableOn).const_mul 2)).add
      M.integrable_norm_sq.integrableOn)
  have hint_Ico : ∀ x : ℝ², IntegrableOn (fun s : ℝ => (M.μ {z : ℝ² | ‖x - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal)
      (Set.Ioo a₀ a₁) volume := by
    intro x
    have hmono : Monotone (fun s : ℝ => (M.μ {z : ℝ² | ‖x - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal) := by
      intro s₁ s₂ hs12
      exact ENNReal.toReal_mono (measure_ne_top M.μ _) (measure_mono fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2 hs12⟩)
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hmono.measurable.aestronglyMeasurable 1 ?_
    filter_upwards with s
    have h1 : 0 ≤ (M.μ {z : ℝ² | ‖x - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal := ENNReal.toReal_nonneg
    have h2 : (M.μ {z : ℝ² | ‖x - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal ≤ 1 := by
      simpa [measure_univ] using ENNReal.toReal_mono (measure_ne_top M.μ _) (measure_mono (Set.subset_univ _))
    rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2
  have hdiff_id : (M.μ T).toReal * (‖p - cT‖ ^ 2 - ‖p' - cT‖ ^ 2) =
      ∫ s in Set.Ioo a₀ a₁,
        ((M.μ {z : ℝ² | ‖p' - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal -
         (M.μ {z : ℝ² | ‖p - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal) := by
    have hp1 := hpar p; have hp2 := hpar p'
    have hf1 := hfub p hsel_p; have hf2 := hfub p' hsel_p'
    rw [integral_sub (integrableOn_const (measure_lt_top M.μ T).ne) (hint_sq p)] at hf1
    rw [integral_sub (integrableOn_const (measure_lt_top M.μ T).ne) (hint_sq p')] at hf2
    rw [integral_sub (hint_Ico p') (hint_Ico p)]
    linarith
  have hmul_abs : (M.μ T).toReal * |‖p - cT‖ ^ 2 - ‖p' - cT‖ ^ 2| =
      |(M.μ T).toReal * (‖p - cT‖ ^ 2 - ‖p' - cT‖ ^ 2)| := by
    rw [abs_mul, abs_of_pos hμT_pos]
  rw [hmul_abs, hdiff_id]
  calc |∫ s in Set.Ioo a₀ a₁,
          ((M.μ {z : ℝ² | ‖p' - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal -
           (M.μ {z : ℝ² | ‖p - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal)|
      ≤ ∫ s in Set.Ioo a₀ a₁,
          |(M.μ {z : ℝ² | ‖p' - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal -
           (M.μ {z : ℝ² | ‖p - z‖ ^ 2 ∈ Set.Ico a₀ s}).toReal| := abs_integral_le_integral_abs
    _ ≤ ∫ _s in Set.Ioo a₀ a₁, (2 * diskDiscrep M.μ M.S) := by
        apply setIntegral_mono_on ((hint_Ico p').sub (hint_Ico p)).abs
          (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo
        intro s hs
        rw [Pi.sub_apply, abs_sub_comm]
        exact hIco_disc s hs
    _ = 2 * diskDiscrep M.μ M.S * (a₁ - a₀) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ha01, mul_comm]

/-! ### Lemma 2.1: Quantile displacement bound on `[0, 2π]` (both continuous and finite-set forms) -/

/-- Pure 1D quantile bound: if `F : ℝ → ℝ` is monotone on `[0, 2π]` with `F 0 = 0`, `F (2π) = 1`,
and satisfies `|F(t) - t / (2π)| ≤ D` for all `t ∈ [0, 2π]`, then for any `u ∈ (0, 1)` and
`q = sInf {t ∈ [0, 2π] | u ≤ F(t)}`, we have `|q - 2π u| ≤ 2π D` (when `F` is right-continuous,
or even WITHOUT right-continuity! Let's check!). -/
lemma quantile_bound_of_cdf_approx {F : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hmono : MonotoneOn F (Set.Icc 0 (2 * Real.pi)))
    (hF0 : F 0 = 0) (hF2pi : F (2 * Real.pi) = 1)
    (happrox : ∀ t ∈ Set.Icc 0 (2 * Real.pi), |F t - t / (2 * Real.pi)| ≤ D)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |sInf {t ∈ Set.Icc 0 (2 * Real.pi) | u ≤ F t} - 2 * Real.pi * u| ≤ 2 * Real.pi * D := by
  set E : Set ℝ := {t ∈ Set.Icc 0 (2 * Real.pi) | u ≤ F t}
  have hpi := Real.pi_pos
  have hE_ne : E.Nonempty := ⟨2 * Real.pi, ⟨⟨by positivity, le_rfl⟩, by rw [hF2pi]; exact hu1⟩⟩
  have hE_bdd : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
  set q := sInf E with hq_def
  have hq0 : 0 ≤ q := le_csInf hE_ne (fun t ht => ht.1.1)
  have hq2pi : q ≤ 2 * Real.pi := csInf_le hE_bdd ⟨⟨by positivity, le_rfl⟩, by rw [hF2pi]; exact hu1⟩
  rw [abs_le]
  constructor
  · -- Lower bound: q ≥ 2π (u - D), i.e. u ≤ q / (2π) + D
    -- For every ε > 0, there exists t ∈ E with t < q + ε; then u ≤ F t ≤ t/(2π) + D < (q+ε)/(2π) + D!
    by_contra hlt; push Not at hlt
    set δ := (2 * Real.pi * u - 2 * Real.pi * D - q) / 2 with hδ_def
    have hδ : 0 < δ := by rw [hδ_def]; linarith
    obtain ⟨t, htE, ht_lt⟩ := Real.lt_sInf_add_pos hE_ne hδ
    have ht_approx := (abs_le.mp (happrox t htE.1)).2
    have hu_le : u ≤ t / (2 * Real.pi) + D := le_trans htE.2 (by linarith)
    have hmul : 2 * Real.pi * u ≤ t + 2 * Real.pi * D := by
      have := mul_le_mul_of_nonneg_left hu_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have hc : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp [ne_of_gt hpi]
      linarith
    rw [← hq_def] at ht_lt
    linarith [hδ_def]
  · -- Upper bound: q ≤ 2π (u + D), i.e. q / (2π) - D ≤ u
    -- For every s ∈ [0, q), s ∉ E so F s < u, hence s/(2π) - D ≤ F s < u!
    by_contra hgt; push Not at hgt
    set s := (q + max 0 (2 * Real.pi * u + 2 * Real.pi * D)) / 2 with hs_def
    have hmax_lt : max 0 (2 * Real.pi * u + 2 * Real.pi * D) < q :=
      max_lt (by linarith [show 0 ≤ 2 * Real.pi * u + 2 * Real.pi * D by positivity]) (by linarith)
    have hs_lt_q : s < q := by rw [hs_def]; linarith
    have hs_mem : s ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨by rw [hs_def]; linarith [le_max_left (0 : ℝ) (2 * Real.pi * u + 2 * Real.pi * D)], by linarith⟩
    have hs_not : s ∉ E := fun h => not_le.mpr hs_lt_q (csInf_le hE_bdd h)
    have hFs_lt : F s < u := by
      by_contra hge; push Not at hge
      exact hs_not ⟨hs_mem, hge⟩
    have hs_approx := (abs_le.mp (happrox s hs_mem)).1
    have hs_le : s / (2 * Real.pi) - D < u := by linarith
    have hmul : s - 2 * Real.pi * D < 2 * Real.pi * u := by
      have := mul_lt_mul_of_pos_left hs_le (by positivity : (0 : ℝ) < 2 * Real.pi)
      have hc : 2 * Real.pi * (s / (2 * Real.pi)) = s := by field_simp [ne_of_gt hpi]
      linarith
    have hmax_ge : 2 * Real.pi * u + 2 * Real.pi * D ≤ max 0 (2 * Real.pi * u + 2 * Real.pi * D) :=
      le_max_right _ _
    have hs_ge : 2 * Real.pi * u + 2 * Real.pi * D < s := by rw [hs_def]; linarith
    linarith

/-- Finite-set exact quantile matching (used in Cor. 1.3):
if `θ : Fin n → ℝ` is monotone in `(0, 2π)` and for every `t ∈ [0, 2π]` the empirical CDF
`F(t) = (#{j | θ j ≤ t}) / n` satisfies `|F(t) - t / (2π)| ≤ D`, then for EVERY `j : Fin n`,
`|θ j - 2π * (j + 1/2) / n| ≤ 2π * D`. -/
lemma finite_quantile_matching {n : ℕ} (hn : 1 ≤ n) {θ : Fin n → ℝ}
    (hmono : Monotone θ) (hrange : ∀ j : Fin n, θ j ∈ Set.Ioo 0 (2 * Real.pi))
    {D : ℝ} (hD : 0 ≤ D)
    (happrox : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      |((Finset.univ.filter fun j : Fin n => θ j ≤ t).card : ℝ) / (n : ℝ) - t / (2 * Real.pi)| ≤ D)
    (j : Fin n) :
    |θ j - 2 * Real.pi * ((j : ℝ) + 1 / 2) / (n : ℝ)| ≤ 2 * Real.pi * D := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi := Real.pi_pos
  let F : ℝ → ℝ := fun t => ((Finset.univ.filter fun k : Fin n => θ k ≤ t).card : ℝ) / (n : ℝ)
  have hF_mono : MonotoneOn F (Set.Icc 0 (2 * Real.pi)) := by
    intro a _ b _ hab
    apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
    exact_mod_cast Finset.card_le_card fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_trans (Finset.mem_filter.mp hk).2 hab⟩
  have hF0 : F 0 = 0 := by
    have hemp : Finset.univ.filter (fun k : Fin n => θ k ≤ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _; exact not_le.mpr (hrange k).1
    simp [F, hemp]
  have hF2pi : F (2 * Real.pi) = 1 := by
    have hall : Finset.univ.filter (fun k : Fin n => θ k ≤ 2 * Real.pi) = Finset.univ := by
      ext k; simp [le_of_lt (hrange k).2]
    simp [F, hall, div_self (ne_of_gt hn_pos)]
  set u : ℝ := ((j : ℝ) + 1 / 2) / (n : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    rw [div_le_one hn_pos]
    have hj : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    linarith
  -- Show θ j = sInf {t ∈ [0, 2π] | u ≤ F t}
  have hθj_eq : θ j = sInf {t ∈ Set.Icc 0 (2 * Real.pi) | u ≤ F t} := by
    apply le_antisymm
    · have hne : ({t ∈ Set.Icc 0 (2 * Real.pi) | u ≤ F t} : Set ℝ).Nonempty :=
        ⟨2 * Real.pi, ⟨⟨by positivity, le_rfl⟩, by rw [hF2pi]; exact hu1⟩⟩
      apply le_csInf hne
      intro t ht
      by_contra hlt; push Not at hlt
      -- If t < θ j, then every k with θ k ≤ t has k < j (by monotonicity of θ), so card ≤ j!
      have hsub : Finset.univ.filter (fun k : Fin n => θ k ≤ t) ⊆
          Finset.univ.filter (fun k : Fin n => k.val < j.val) := by
        intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
        by_contra hge; push Not at hge
        have : θ j ≤ θ k := hmono (Fin.le_def.mpr hge)
        linarith [(Finset.mem_filter.mp hk).2]
      have hcard_lt : (Finset.univ.filter fun k : Fin n => k.val < j.val).card ≤ j.val := by
        have hbij : (Finset.univ.filter fun k : Fin n => k.val < j.val).card ≤ (Finset.range j.val).card := by
          refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
          · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          · intro k₁ _ k₂ _ h; exact Fin.ext h
        simpa using hbij
      have hle_j : ((Finset.univ.filter fun k : Fin n => θ k ≤ t).card : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) hcard_lt
      have hFt_lt : F t < u := by
        have : F t ≤ (j : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hle_j (le_of_lt hn_pos)
        have hlt' : (j : ℝ) / (n : ℝ) < ((j : ℝ) + 1 / 2) / (n : ℝ) :=
          div_lt_div_of_pos_right (by linarith) hn_pos
        linarith
      linarith [ht.2]
    · apply csInf_le ⟨0, fun t ht => ht.1.1⟩
      refine ⟨⟨le_of_lt (hrange j).1, le_of_lt (hrange j).2⟩, ?_⟩
      -- Every k ≤ j satisfies θ k ≤ θ j, so F (θ j) ≥ (j + 1) / n > u!
      have hsub : Finset.univ.filter (fun k : Fin n => k.val ≤ j.val) ⊆
          Finset.univ.filter (fun k : Fin n => θ k ≤ θ j) := by
        intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmono (Fin.le_def.mpr (Finset.mem_filter.mp hk).2)⟩
      have hcard_ge : j.val + 1 ≤ (Finset.univ.filter fun k : Fin n => k.val ≤ j.val).card := by
        have hinj : (Finset.range (j.val + 1)).card ≤ (Finset.univ.filter fun k : Fin n => k.val ≤ j.val).card := by
          refine Finset.card_le_card_of_injOn
            (fun m => if hm : m < n then ⟨m, hm⟩ else ⟨0, hn⟩) ?_ ?_
          · intro m hm
            have hm_le : m ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hm_lt : m < n := lt_of_le_of_lt hm_le j.isLt
            simp [hm_lt]
            exact hm_le
          · intro m₁ hm₁ m₂ hm₂ heq
            have h1 : m₁ < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)) j.isLt
            have h2 : m₂ < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)) j.isLt
            simp only [h1, h2, dite_true] at heq
            exact congrArg Fin.val heq
        simpa using hinj
      have hgeR : (j : ℝ) + 1 ≤ ((Finset.univ.filter fun k : Fin n => θ k ≤ θ j).card : ℝ) := by
        exact_mod_cast le_trans hcard_ge (Finset.card_le_card hsub)
      have : ((j : ℝ) + 1) / (n : ℝ) ≤ F (θ j) := div_le_div_of_nonneg_right hgeR (le_of_lt hn_pos)
      have hlt' : u ≤ ((j : ℝ) + 1) / (n : ℝ) := div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
      linarith
  have hqb := quantile_bound_of_cdf_approx hD hF_mono hF0 hF2pi happrox hu0 hu1
  rw [← hθj_eq] at hqb
  have heq_u : 2 * Real.pi * u = 2 * Real.pi * ((j : ℝ) + 1 / 2) / (n : ℝ) := by
    simp only [u]; ring
  rwa [heq_u] at hqb

end Erdos655.PTS
