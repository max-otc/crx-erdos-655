module

public import Erdos655.Setup

@[expose] public section

open Filter Finset EuclideanGeometry MeasureTheory

namespace Erdos655.PTS

/-!
# Pham–Tran–Shen (arXiv:2612.00068v1) — Lemma 2.5 (Comparison of arc masses on `𝕋`)

Works with a probability measure `μ : Measure ℝ` supported on `[0, 2π)` (representing `𝕋 = ℝ / 2πℤ`).
-/

/-- Closed arc on `[0, 2π)` of half-width `t` centered at `θ : ℝ` (mod `2π`). -/
def circArc (θ t : ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | distT (x : Real.Angle) (θ : Real.Angle) ≤ t}

lemma distT_le_iff_cos_ge (x θ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    distT (x : Real.Angle) (θ : Real.Angle) ≤ t ↔ Real.cos t ≤ Real.cos (x - θ) := by
  have hcos : Real.cos (distT (x : Real.Angle) (θ : Real.Angle)) = Real.cos (x - θ) := by
    unfold distT
    rw [Real.cos_abs, Real.Angle.cos_toReal, ← Real.Angle.coe_sub, Real.Angle.cos_coe]
  rw [← hcos]
  have hd0 : 0 ≤ distT (x : Real.Angle) (θ : Real.Angle) := distT_nonneg _ _
  have hdpi : distT (x : Real.Angle) (θ : Real.Angle) ≤ Real.pi := distT_le_pi _ _
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨ht0, htpi⟩ ⟨hd0, hdpi⟩).symm

lemma measurableSet_circArc (θ t : ℝ) : MeasurableSet (circArc θ t) := by
  by_cases ht0 : t < 0
  · have hemp : circArc θ t = ∅ := by
      ext x; simp only [circArc, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _; exact lt_of_lt_of_le ht0 (distT_nonneg _ _)
    rw [hemp]; exact MeasurableSet.empty
  push Not at ht0
  by_cases htpi : Real.pi < t
  · have hall : circArc θ t = Set.Ico (0 : ℝ) (2 * Real.pi) := by
      ext x; simp only [circArc, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _; exact le_trans (distT_le_pi _ _) (le_of_lt htpi)
    rw [hall]; exact measurableSet_Ico
  push Not at htpi
  have hEq : circArc θ t = Set.Ico (0 : ℝ) (2 * Real.pi) ∩ {x : ℝ | Real.cos t ≤ Real.cos (x - θ)} := by
    ext x; simp only [circArc, Set.mem_ofPred_eq, Set.mem_inter_iff, distT_le_iff_cos_ge x θ ht0 htpi]
  rw [hEq]
  exact measurableSet_Ico.inter
    (measurableSet_le measurable_const (Real.continuous_cos.comp (continuous_id.sub continuous_const)).measurable)

lemma distT_coe_eq_min {d : ℝ} (hd1 : -2 * Real.pi < d) (hd2 : d < 2 * Real.pi) :
    |((d : ℝ) : Real.Angle).toReal| = min |d| (2 * Real.pi - |d|) := by
  rcases lt_or_ge (-Real.pi) d with h1 | h1
  · rcases le_or_gt d Real.pi with h2 | h2
    · have htr : ((d : ℝ) : Real.Angle).toReal = d :=
        Real.Angle.toReal_coe_eq_self_iff.mpr ⟨h1, h2⟩
      rw [htr, min_eq_left]
      have := abs_le.mpr ⟨le_of_lt h1, h2⟩
      linarith
    · -- π < d < 2π ⇒ d - 2π ∈ (-π, 0)
      have hcoe : ((d : ℝ) : Real.Angle) = ((d - 2 * Real.pi : ℝ) : Real.Angle) := by
        rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
      have htr : ((d : ℝ) : Real.Angle).toReal = d - 2 * Real.pi := by
        rw [hcoe]; exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩
      rw [htr, abs_of_neg (by linarith), abs_of_pos (by linarith [Real.pi_pos]), min_eq_right (by linarith)]
      ring
  · -- -2π < d ≤ -π ⇒ d + 2π ∈ (0, π]
    have hcoe : ((d : ℝ) : Real.Angle) = ((d + 2 * Real.pi : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    have htr : ((d : ℝ) : Real.Angle).toReal = d + 2 * Real.pi := by
      rw [hcoe]; exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩
    rw [htr, abs_of_pos (by linarith), abs_of_neg (by linarith [Real.pi_pos]), min_eq_right (by linarith)]
    ring

/-- Exact Lebesgue measure of `circArc θ t` when `θ ∈ [0, 2π)` and `0 ≤ t ≤ π`. -/
lemma volume_circArc {θ t : ℝ} (hθ0 : 0 ≤ θ) (hθ2pi : θ < 2 * Real.pi)
    (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    (volume (circArc θ t)).toReal = 2 * t := by
  have hpi := Real.pi_pos
  have hiff : ∀ x ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      distT (x : Real.Angle) (θ : Real.Angle) ≤ t ↔
      (|x - θ| ≤ t ∨ 2 * Real.pi - t ≤ x - θ ∨ 2 * Real.pi - t ≤ θ - x) := by
    intro x hx
    unfold distT
    rw [← Real.Angle.coe_sub, distT_coe_eq_min (by linarith [hx.1, hθ2pi]) (by linarith [hx.2, hθ0]), min_le_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · rcases le_or_gt 0 (x - θ) with h0 | h0
        · rw [abs_of_nonneg h0] at h; exact Or.inr (Or.inl (by linarith))
        · rw [abs_of_neg h0] at h; exact Or.inr (Or.inr (by linarith))
    · rintro (h | h | h)
      · exact Or.inl h
      · right; rw [abs_of_nonneg (by linarith)]; linarith
      · right; rw [abs_of_nonpos (by linarith)]; linarith
  by_cases h1 : θ < t
  · -- circArc θ t = Icc 0 (θ + t) ∪ Ico (2π + θ - t) (2π) (disjoint since θ + t < 2t ≤ 2π and if = then handled!)
    by_cases ht_eq : t = Real.pi
    · subst ht_eq
      have hall : circArc θ Real.pi = Set.Ico (0 : ℝ) (2 * Real.pi) := by
        ext x; simp only [circArc, Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro _; exact distT_le_pi _ _
      rw [hall, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by positivity)]
    have ht_lt : t < Real.pi := lt_of_le_of_ne htpi ht_eq
    have hEq : circArc θ t = Set.Icc (0 : ℝ) (θ + t) ∪ Set.Ico (2 * Real.pi + θ - t) (2 * Real.pi) := by
      ext x
      simp only [circArc, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨hx, hd⟩
        rw [hiff x hx] at hd
        rcases hd with h | h | h
        · rw [abs_le] at h; left; exact ⟨hx.1, by linarith⟩
        · right; exact ⟨by linarith, hx.2⟩
        · linarith [hx.1]
      · rintro (⟨h0, hup⟩ | ⟨hlo, hup⟩)
        · have hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨h0, by linarith⟩
          refine ⟨hx, (hiff x hx).mpr (Or.inl ?_)⟩
          rw [abs_le]; constructor <;> linarith
        · have hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith, hup⟩
          refine ⟨hx, (hiff x hx).mpr (Or.inr (Or.inl (by linarith)))⟩
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (θ + t)) (Set.Ico (2 * Real.pi + θ - t) (2 * Real.pi)) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
    rw [hEq, measure_union hdisj measurableSet_Ico,
      ENNReal.toReal_add measure_Icc_lt_top.ne measure_Ico_lt_top.ne]
    have hA : (volume (Set.Icc (0 : ℝ) (θ + t))).toReal = θ + t := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hB : (volume (Set.Ico (2 * Real.pi + θ - t) (2 * Real.pi))).toReal = t - θ := by
      rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]; ring
    linarith
  · push Not at h1
    by_cases h2 : 2 * Real.pi - t < θ
    · by_cases ht_eq : t = Real.pi
      · subst ht_eq
        have hall : circArc θ Real.pi = Set.Ico (0 : ℝ) (2 * Real.pi) := by
          ext x; simp only [circArc, Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro _; exact distT_le_pi _ _
        rw [hall, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by positivity)]
      have ht_lt : t < Real.pi := lt_of_le_of_ne htpi ht_eq
      have hEq : circArc θ t = Set.Icc (0 : ℝ) (θ + t - 2 * Real.pi) ∪ Set.Ico (θ - t) (2 * Real.pi) := by
        ext x
        simp only [circArc, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc, Set.mem_Ico]
        constructor
        · rintro ⟨hx, hd⟩
          rw [hiff x hx] at hd
          rcases hd with h | h | h
          · rw [abs_le] at h; right; exact ⟨by linarith, hx.2⟩
          · linarith [hx.2]
          · left; exact ⟨hx.1, by linarith⟩
        · rintro (⟨h0, hup⟩ | ⟨hlo, hup⟩)
          · have hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨h0, by linarith⟩
            refine ⟨hx, (hiff x hx).mpr (Or.inr (Or.inr (by linarith)))⟩
          · have hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith, hup⟩
            refine ⟨hx, (hiff x hx).mpr (Or.inl ?_)⟩
            rw [abs_le]; constructor <;> linarith
      have hdisj : Disjoint (Set.Icc (0 : ℝ) (θ + t - 2 * Real.pi)) (Set.Ico (θ - t) (2 * Real.pi)) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
      rw [hEq, measure_union hdisj measurableSet_Ico,
        ENNReal.toReal_add measure_Icc_lt_top.ne measure_Ico_lt_top.ne]
      have hA : (volume (Set.Icc (0 : ℝ) (θ + t - 2 * Real.pi))).toReal = θ + t - 2 * Real.pi := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      have hB : (volume (Set.Ico (θ - t) (2 * Real.pi))).toReal = 2 * Real.pi - (θ - t) := by
        rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
      linarith
    · push Not at h2
      -- Interior case: t ≤ θ ≤ 2π - t, so circArc θ t = Icc (θ - t) (θ + t) \ {2π}
      have hsub1 : Set.Ico (θ - t) (θ + t) ⊆ circArc θ t := by
        intro x hx
        have hx' : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        refine ⟨hx', (hiff x hx').mpr (Or.inl ?_)⟩
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      have hsub2 : circArc θ t ⊆ Set.Icc (θ - t) (θ + t) ∪ {0} := by
        intro x ⟨hx, hd⟩
        rw [hiff x hx] at hd
        rcases hd with h | h | h
        · rw [abs_le] at h; exact Or.inl ⟨by linarith, by linarith⟩
        · linarith [hx.2]
        · right
          rw [Set.mem_singleton_iff]
          linarith [hx.1]
      have hlo : (volume (Set.Ico (θ - t) (θ + t))).toReal = 2 * t := by
        rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]; ring
      have hhi : (volume (Set.Icc (θ - t) (θ + t))).toReal = 2 * t := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      have hle : volume (circArc θ t) ≤ volume (Set.Icc (θ - t) (θ + t)) := by
        calc volume (circArc θ t) ≤ volume (Set.Icc (θ - t) (θ + t) ∪ {0}) := measure_mono hsub2
          _ ≤ volume (Set.Icc (θ - t) (θ + t)) + volume ({0} : Set ℝ) := measure_union_le _ _
          _ = volume (Set.Icc (θ - t) (θ + t)) := by rw [Real.volume_singleton, add_zero]
      apply le_antisymm
      · calc (volume (circArc θ t)).toReal ≤ (volume (Set.Icc (θ - t) (θ + t))).toReal :=
              ENNReal.toReal_mono measure_Icc_lt_top.ne hle
          _ = 2 * t := hhi
      · calc 2 * t = (volume (Set.Ico (θ - t) (θ + t))).toReal := hlo.symm
          _ ≤ (volume (circArc θ t)).toReal :=
              ENNReal.toReal_mono (ne_top_of_le_ne_top measure_Icc_lt_top.ne hle) (measure_mono hsub1)

/-- Average arc mass identity (Fubini, Pham–Tran–Shen p. 10):
for a probability measure `μ` supported on `[0, 2π)` and `0 ≤ t ≤ π`,
`∫ θ in Ico 0 (2π), (μ (circArc θ t)).toReal = 2 * t`. -/
lemma avg_circArc_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), (μ (circArc θ t)).toReal = 2 * t := by
  let ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))
  haveI : IsFiniteMeasure ν := ⟨by simp only [ν, Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
  let A : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
    p.2 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ Real.cos t ≤ Real.cos (p.1 - p.2)}
  have hA_meas : MeasurableSet A :=
    (measurableSet_Ico.preimage measurable_fst).inter
      ((measurableSet_Ico.preimage measurable_snd).inter
        (measurableSet_le measurable_const
          (Real.continuous_cos.comp (continuous_fst.sub continuous_snd)).measurable))
  let f : ℝ × ℝ → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hf_int : Integrable f (μ.prod ν) := Integrable.indicator (integrable_const 1) hA_meas
  have hswap := MeasureTheory.integral_integral_swap (f := fun x θ => f (x, θ)) hf_int
  have hL : ∫ x, ∫ θ, f (x, θ) ∂ν ∂μ = 2 * t := by
    have h1 : ∀ᵐ x ∂μ, ∫ θ, f (x, θ) ∂ν = 2 * t := by
      have hae : ∀ᵐ x ∂μ, x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by rw [ae_iff]; exact hsupp
      filter_upwards [hae] with x hx
      have hfun : (fun θ => f (x, θ)) = (circArc x t).indicator (fun _ => (1 : ℝ)) := by
        ext θ
        simp only [f, A, circArc, Set.indicator, Set.mem_ofPred_eq, hx, true_and]
        by_cases hθ : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
        · simp only [hθ, true_and]
          have heq : Real.cos (x - θ) = Real.cos (θ - x) := by rw [← Real.cos_neg]; congr 1; ring
          simp only [heq, ← distT_le_iff_cos_ge θ x ht0 htpi]
        · simp [hθ]
      rw [hfun, integral_indicator (measurableSet_circArc x t),
        Measure.restrict_restrict (measurableSet_circArc x t),
        Set.inter_eq_left.mpr (fun _ h => h.1),
        setIntegral_const, Measure.real, smul_eq_mul, mul_one,
        volume_circArc hx.1 hx.2 ht0 htpi]
    rw [integral_congr_ae h1, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hR : ∫ θ, ∫ x, f (x, θ) ∂μ ∂ν =
      ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), (μ (circArc θ t)).toReal := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro θ hθ
    have hfun : (fun x => f (x, θ)) = (circArc θ t).indicator (fun _ => (1 : ℝ)) := by
      ext x
      simp only [f, A, circArc, Set.indicator, Set.mem_ofPred_eq, hθ, true_and]
      by_cases hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
      · simp only [hx, true_and, ← distT_le_iff_cos_ge x θ ht0 htpi]
      · simp [hx]
    dsimp only
    rw [hfun, integral_indicator (measurableSet_circArc θ t), setIntegral_const, Measure.real,
      smul_eq_mul, mul_one]
  rw [← hR, ← hswap, hL]

/-- Helper: oscillation of `circArc θ t` bounds `|(μ (circArc θ t)).toReal - t / π|`. -/
lemma abs_circArc_sub_avg_le_osc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ = 0)
    {t M : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi)
    (hosc : ∀ θ₁ θ₂ : ℝ, |(μ (circArc θ₁ t)).toReal - (μ (circArc θ₂ t)).toReal| ≤ M)
    (θ : ℝ) :
    |(μ (circArc θ t)).toReal - t / Real.pi| ≤ M := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint : IntegrableOn (fun φ : ℝ => (μ (circArc φ t)).toReal) (Set.Ico (0 : ℝ) (2 * Real.pi)) volume := by
    let ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))
    haveI : IsFiniteMeasure ν := ⟨by simp only [ν, Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
    let A : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      p.2 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ Real.cos t ≤ Real.cos (p.2 - p.1)}
    have hA : MeasurableSet A :=
      (measurableSet_Ico.preimage measurable_fst).inter
        ((measurableSet_Ico.preimage measurable_snd).inter
          (measurableSet_le measurable_const
            (Real.continuous_cos.comp (continuous_snd.sub continuous_fst)).measurable))
    have hf_int : Integrable (A.indicator (fun _ => (1 : ℝ))) (ν.prod μ) :=
      Integrable.indicator (integrable_const 1) hA
    have h1 : IntegrableOn (fun φ => ∫ x, A.indicator (fun _ => (1 : ℝ)) (φ, x) ∂μ)
        (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
      hf_int.integral_prod_left
    refine h1.congr_fun (fun φ hφ => ?_) measurableSet_Ico
    have hfun : (fun x => A.indicator (fun _ => (1 : ℝ)) (φ, x)) =
        (circArc φ t).indicator (fun _ => (1 : ℝ)) := by
      ext x
      simp only [A, circArc, Set.indicator, Set.mem_ofPred_eq, hφ, true_and]
      by_cases hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
      · simp only [hx, true_and, ← distT_le_iff_cos_ge x φ ht0 htpi]
      · simp [hx]
    dsimp only
    rw [hfun, integral_indicator (measurableSet_circArc φ t), setIntegral_const, Measure.real,
      smul_eq_mul, mul_one]
  have havg := avg_circArc_mass μ hsupp ht0 htpi
  have hid : (μ (circArc θ t)).toReal - t / Real.pi =
      (2 * Real.pi)⁻¹ * ∫ φ in Set.Ico (0 : ℝ) (2 * Real.pi),
        ((μ (circArc θ t)).toReal - (μ (circArc φ t)).toReal) := by
    rw [integral_sub (integrableOn_const measure_Ico_lt_top.ne) hint,
      setIntegral_const, Real.volume_real_Ico_of_le (by positivity), sub_zero,
      smul_eq_mul, havg]
    field_simp [ne_of_gt hpi]
  rw [hid, abs_mul, abs_of_pos (inv_pos.mpr h2pi)]
  calc (2 * Real.pi)⁻¹ * |∫ φ in Set.Ico (0 : ℝ) (2 * Real.pi),
          ((μ (circArc θ t)).toReal - (μ (circArc φ t)).toReal)|
      ≤ (2 * Real.pi)⁻¹ * ∫ φ in Set.Ico (0 : ℝ) (2 * Real.pi),
          |(μ (circArc θ t)).toReal - (μ (circArc φ t)).toReal| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (le_of_lt (inv_pos.mpr h2pi))
    _ ≤ (2 * Real.pi)⁻¹ * ∫ _φ in Set.Ico (0 : ℝ) (2 * Real.pi), M := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos.mpr h2pi))
        exact setIntegral_mono_on ((integrableOn_const measure_Ico_lt_top.ne).sub hint).abs
          (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico fun φ _ => hosc θ φ
    _ = M := by
        rw [setIntegral_const, Real.volume_real_Ico_of_le (by positivity), sub_zero,
          smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt h2pi), one_mul]

/-- Helper: `distT ((x : ℝ) : Angle) ((θ : ℝ) : Angle) ≤ |x - θ|`. -/
lemma distT_coe_le_abs_sub (x θ : ℝ) :
    distT (x : Real.Angle) (θ : Real.Angle) ≤ |x - θ| := by
  unfold distT
  rw [← Real.Angle.coe_sub]
  exact abs_toReal_coe_le_abs (x - θ)

/-- Helper: `circArc` is `2π`-periodic in its center. -/
lemma circArc_add_two_pi (θ t : ℝ) : circArc (θ + 2 * Real.pi) t = circArc θ t := by
  ext x
  simp only [circArc, Set.mem_ofPred_eq, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

/-- Helper: `circArc` is invariant under adding integer multiples of `2π` to center. -/
lemma circArc_eq_of_angle_eq {θ₁ θ₂ t : ℝ} (h : (θ₁ : Real.Angle) = (θ₂ : Real.Angle)) :
    circArc θ₁ t = circArc θ₂ t := by
  ext x; simp only [circArc, Set.mem_ofPred_eq, h]

/-- Helper: if `x ∈ Ico 0 (2π)` and `|distT x θ - t| ≤ r` (with `0 ≤ t ≤ π/2`), then
`x ∈ circArc (θ - t) r ∪ circArc (θ + t) r`. -/
lemma mem_circArc_pm_of_abs_distT_sub_le {x θ t r : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (h : |distT (x : Real.Angle) (θ : Real.Angle) - t| ≤ r) :
    x ∈ circArc (θ - t) r ∪ circArc (θ + t) r := by
  set d := (((x - θ : ℝ) : Real.Angle)).toReal
  have hd_abs : distT (x : Real.Angle) (θ : Real.Angle) = |d| := by
    unfold distT; rw [← Real.Angle.coe_sub]
  have hd_coe : (d : Real.Angle) = ((x - θ : ℝ) : Real.Angle) := Real.Angle.coe_toReal _
  rcases le_or_gt 0 d with hd0 | hd0
  · right
    refine ⟨hx, ?_⟩
    rw [hd_abs, abs_of_nonneg hd0] at h
    unfold distT
    have hsub : (x : Real.Angle) - ((θ + t : ℝ) : Real.Angle) = ((d - t : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_sub, hd_coe, Real.Angle.coe_sub, Real.Angle.coe_add]; abel
    rw [hsub]
    exact le_trans (abs_toReal_coe_le_abs (d - t)) h
  · left
    refine ⟨hx, ?_⟩
    rw [hd_abs, abs_of_neg hd0] at h
    unfold distT
    have hsub : (x : Real.Angle) - ((θ - t : ℝ) : Real.Angle) = ((d + t : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, hd_coe, Real.Angle.coe_sub, Real.Angle.coe_sub]; abel
    rw [hsub]
    have h' : |d + t| ≤ r := by
      have : |d + t| = |-d - t| := by rw [← abs_neg]; congr 1; ring
      rw [this]; exact h
    exact le_trans (abs_toReal_coe_le_abs (d + t)) h'

/-- Helper: for any `x` and `m, r` with `0 ≤ r ≤ π`, `distT x m ≤ r` iff there exists
`y ∈ [m - r, m + r]` with `(x : Angle) = (y : Angle)`. -/
lemma distT_le_iff_exists_mem_Icc {x m r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    distT (x : Real.Angle) (m : Real.Angle) ≤ r ↔
      ∃ y ∈ Set.Icc (m - r) (m + r), (x : Real.Angle) = (y : Real.Angle) := by
  constructor
  · intro h
    set d := ((x : Real.Angle) - (m : Real.Angle)).toReal
    have hd : |d| ≤ r := h
    refine ⟨m + d, ⟨by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hd).2]⟩, ?_⟩
    rw [Real.Angle.coe_add, Real.Angle.coe_toReal, add_sub_cancel]
  · rintro ⟨y, ⟨hy1, hy2⟩, hxy⟩
    rw [hxy]
    exact le_trans (distT_coe_le_abs_sub y m) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Lower bound for `Metric.infDist` from a pointwise lower bound. -/
lemma le_infDist_of_forall {α : Type*} [PseudoMetricSpace α] {E : Set α} (hne : E.Nonempty)
    {x : α} {a : ℝ} (h : ∀ y ∈ E, a ≤ dist x y) : a ≤ Metric.infDist x E := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).mp hlt
  linarith [h y hy]

/-- Two reals in `[0, 2π)` with the same angle are equal. -/
lemma eq_of_angle_eq_of_mem_Ico {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hy : y ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (h : (x : Real.Angle) = (y : Real.Angle)) : x = y := by
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have hpi := Real.pi_pos
  have hm0 : m = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have h1 : (m : ℝ) ≤ -1 := by
        have : m ≤ -1 := by omega
        exact_mod_cast this
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith [hx.1, hy.2]
    · have h1 : (1 : ℝ) ≤ (m : ℝ) := by
        have : 1 ≤ m := by omega
        exact_mod_cast this
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith [hx.2, hy.1]
  rw [hm0] at hm
  simp only [Int.cast_zero, mul_zero] at hm
  linarith

/-- Helper: a `2π`-periodic set is invariant under every integer multiple of `2π`. -/
lemma mem_iff_add_int_mul_two_pi {E : Set ℝ} (hE_per : ∀ x, x ∈ E ↔ x + 2 * Real.pi ∈ E)
    (k : ℤ) (x : ℝ) : x ∈ E ↔ x + (k : ℝ) * (2 * Real.pi) ∈ E := by
  have hnat : ∀ (n : ℕ) (y : ℝ), y ∈ E ↔ y + (n : ℝ) * (2 * Real.pi) ∈ E := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      have h : y + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = (y + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [h, ← hE_per]
      exact ih y
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [Int.cast_natCast]; exact hnat n x
  · have h := hnat n (x + (((-(n : ℤ)) : ℤ) : ℝ) * (2 * Real.pi))
    have h2 : x + (((-(n : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) + (n : ℝ) * (2 * Real.pi) = x := by
      push_cast; ring
    rw [h2] at h
    exact h.symm

/-- Helper: given a `2π`-periodic closed set `E ⊆ ℝ` that is neither empty, nor a single mod-`2π`
point, nor all of `ℝ`, there exists a longest open gap `(b₀ - g, b₀)` disjoint from `E`
with `0 < g < 2π`, `b₀ ∈ E`, `b₀ - g ∈ E`, and every `θ : ℝ` within `distT ≤ g / 2` of `E`. -/
lemma exists_longest_gap {E : Set ℝ} (hE_cl : IsClosed E)
    (hE_per : ∀ x, x ∈ E ↔ x + 2 * Real.pi ∈ E)
    (hE_ne : E.Nonempty)
    (hE_two : ∃ a ∈ E, ∃ b ∈ E, (a : Real.Angle) ≠ (b : Real.Angle))
    (hE_not_all : ∃ x : ℝ, x ∉ E) :
    ∃ b₀ g : ℝ, 0 < g ∧ g < 2 * Real.pi ∧ b₀ ∈ E ∧ (b₀ - g) ∈ E ∧
      (∀ y, b₀ - g < y → y < b₀ → y ∉ E) ∧
      (∀ θ : ℝ, ∃ φ ∈ E, distT (θ : Real.Angle) (φ : Real.Angle) ≤ g / 2) := by
  have hpi := Real.pi_pos
  have hE_perZ : ∀ (k : ℤ) (x : ℝ), x ∈ E ↔ x + (k : ℝ) * (2 * Real.pi) ∈ E :=
    mem_iff_add_int_mul_two_pi hE_per
  -- Define distance to E in ℝ: since E is 2π-periodic, dist(θ, E) = inf_{φ ∈ E} |θ - φ| = inf_{φ ∈ E} distT θ φ!
  have hdist_eq : ∀ θ : ℝ, Metric.infDist θ E ≤ Real.pi := by
    intro θ
    obtain ⟨φ₀, hφ₀⟩ := hE_ne
    -- Pick k ∈ ℤ with |θ - (φ₀ + k * 2π)| ≤ π
    set d := ((θ : Real.Angle) - (φ₀ : Real.Angle)).toReal
    have hd_le : |d| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
    have hd_coe : ((θ - d : ℝ) : Real.Angle) = (φ₀ : Real.Angle) := by
      rw [Real.Angle.coe_sub, Real.Angle.coe_toReal, sub_sub_cancel]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hd_coe
    have hmem : θ - d ∈ E := by
      have : θ - d = φ₀ + (k : ℝ) * (2 * Real.pi) := by linarith
      rw [this]; exact (hE_perZ k φ₀).mp hφ₀
    calc Metric.infDist θ E ≤ dist θ (θ - d) := Metric.infDist_le_dist_of_mem hmem
      _ = |d| := by rw [Real.dist_eq]; simp
      _ ≤ Real.pi := hd_le
  -- infDist(·, E) is continuous on the compact interval [0, 2π], so attains a maximum h at some θ₀ ∈ [0, 2π]
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
      (Metric.continuous_infDist_pt E).continuousOn
  set h := Metric.infDist θ₀ E
  -- Every θ : ℝ has infDist θ E ≤ h (by 2π-periodicity of E)
  have hmax_all : ∀ θ : ℝ, Metric.infDist θ E ≤ h := by
    intro θ
    -- Shift θ into [0, 2π)
    set k : ℤ := ⌊θ / (2 * Real.pi)⌋
    set θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ'0 : 0 ≤ θ' := by
      have := Int.floor_le (θ / (2 * Real.pi))
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have := (le_div_iff₀ h2pi).mp this
      linarith
    have hθ'2 : θ' ≤ 2 * Real.pi := by
      have := Int.lt_floor_add_one (θ / (2 * Real.pi))
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have := (div_lt_iff₀ h2pi).mp this
      linarith
    have hinf_eq : Metric.infDist θ E = Metric.infDist θ' E := by
      apply le_antisymm
      · refine le_infDist_of_forall hE_ne fun y hy => ?_
        have hy' : y + (k : ℝ) * (2 * Real.pi) ∈ E := (hE_perZ k y).mp hy
        calc Metric.infDist θ E ≤ dist θ (y + (k : ℝ) * (2 * Real.pi)) := Metric.infDist_le_dist_of_mem hy'
          _ = dist θ' y := by rw [Real.dist_eq, Real.dist_eq]; congr 1; simp only [θ']; ring
      · refine le_infDist_of_forall hE_ne fun y hy => ?_
        have hy' : y + ((-k : ℤ) : ℝ) * (2 * Real.pi) ∈ E := (hE_perZ (-k) y).mp hy
        calc Metric.infDist θ' E ≤ dist θ' (y + ((-k : ℤ) : ℝ) * (2 * Real.pi)) :=
              Metric.infDist_le_dist_of_mem hy'
          _ = dist θ y := by rw [Real.dist_eq, Real.dist_eq]; congr 1; simp only [θ']; push_cast; ring
    rw [hinf_eq]
    exact hθ₀_max ⟨hθ'0, hθ'2⟩
  -- h > 0 since there exists x ∉ E and E is closed
  have hh_pos : 0 < h := by
    obtain ⟨x, hx⟩ := hE_not_all
    have hpos : 0 < Metric.infDist x E := by
      by_contra hle
      push Not at hle
      have h0 : Metric.infDist x E = 0 := le_antisymm hle Metric.infDist_nonneg
      exact hx ((hE_cl.mem_iff_infDist_zero hE_ne).mpr h0)
    exact lt_of_lt_of_le hpos (hmax_all x)
  -- h < π since E has two points with distinct angles
  have hh_lt_pi : h < Real.pi := by
    have hle : h ≤ Real.pi := hdist_eq θ₀
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      -- If infDist θ₀ E = π, then every point y ∈ E has (y : Angle) = (θ₀ + π : Angle)
      have hall_antipode : ∀ y ∈ E, (y : Real.Angle) = ((θ₀ + Real.pi : ℝ) : Real.Angle) := by
        intro y hy
        set d := ((y : Real.Angle) - (θ₀ : Real.Angle)).toReal
        have hd_le : |d| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
        have hd_coe : ((θ₀ + d : ℝ) : Real.Angle) = (y : Real.Angle) := by
          rw [Real.Angle.coe_add, Real.Angle.coe_toReal, add_sub_cancel]
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hd_coe
        have hmem : θ₀ + d ∈ E := by
          have : θ₀ + d = y + (k : ℝ) * (2 * Real.pi) := by linarith
          rw [this]; exact (hE_perZ k y).mp hy
        have hge : Real.pi ≤ |d| := by
          have h1 : h ≤ dist θ₀ (θ₀ + d) := Metric.infDist_le_dist_of_mem hmem
          have h2 : dist θ₀ (θ₀ + d) = |d| := by
            rw [Real.dist_eq, show θ₀ - (θ₀ + d) = -d by ring, abs_neg]
          linarith
        have habs : |d| = Real.pi := le_antisymm hd_le hge
        have hd_eq : d = Real.pi ∨ d = -Real.pi := abs_eq (le_of_lt hpi) |>.mp habs
        rw [← hd_coe]
        rcases hd_eq with hd | hd
        · rw [hd]
        · rw [hd, Real.Angle.coe_add, Real.Angle.coe_add, Real.Angle.coe_neg, Real.Angle.neg_coe_pi]
      obtain ⟨a, ha, b, hb, hab⟩ := hE_two
      exact hab ((hall_antipode a ha).trans (hall_antipode b hb).symm)
  -- Open interval (θ₀ - h, θ₀ + h) is disjoint from E
  have hgap : ∀ y, θ₀ - h < y → y < θ₀ + h → y ∉ E := by
    intro y hy1 hy2 hyE
    have hle : h ≤ dist θ₀ y := Metric.infDist_le_dist_of_mem hyE
    have hlt : dist θ₀ y < h := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    linarith
  -- Both endpoints θ₀ + h and θ₀ - h belong to E
  have hright : θ₀ + h ∈ E := by
    by_contra hnot
    obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp hE_cl.isOpen_compl (θ₀ + h) hnot
    set δ := min (ε / 2) (min (h / 2) ((Real.pi - h) / 2))
    have hδpos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ h / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ3 : δ ≤ (Real.pi - h) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    -- Every y ∈ E has dist (θ₀ + δ) y ≥ h + δ/2 (contradicting infDist (θ₀ + δ) E ≤ h)
    have hfar : ∀ y ∈ E, h + δ / 2 ≤ dist (θ₀ + δ) y := by
      intro y hy
      rw [Real.dist_eq]
      rcases le_or_gt y (θ₀ - h) with hyL | hyR
      · -- y ≤ θ₀ - h ⇒ (θ₀ + δ) - y ≥ h + δ
        rw [abs_of_nonneg (by linarith)]; linarith
      · -- Since (θ₀ - h, θ₀ + h) is disjoint from E, y ≥ θ₀ + h
        have hy_ge : θ₀ + h ≤ y := by
          by_contra hlt; push Not at hlt; exact hgap y hyR hlt hy
        -- Since Ball(θ₀ + h, ε) ⊆ Eᶜ, y ≥ θ₀ + h + ε
        have hy_ge2 : θ₀ + h + ε ≤ y := by
          by_contra hlt; push Not at hlt
          have hmem : y ∈ Metric.ball (θ₀ + h) ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
          exact hεball hmem hy
        rw [abs_of_neg (by linarith)]; linarith
    have hinf_ge : h + δ / 2 ≤ Metric.infDist (θ₀ + δ) E := by
      exact le_infDist_of_forall hE_ne hfar
    linarith [hmax_all (θ₀ + δ)]
  have hleft : θ₀ - h ∈ E := by
    by_contra hnot
    obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp hE_cl.isOpen_compl (θ₀ - h) hnot
    set δ := min (ε / 2) (min (h / 2) ((Real.pi - h) / 2))
    have hδpos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ h / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hfar : ∀ y ∈ E, h + δ / 2 ≤ dist (θ₀ - δ) y := by
      intro y hy
      rw [Real.dist_eq]
      rcases le_or_gt (θ₀ + h) y with hyR | hyL
      · rw [abs_of_neg (by linarith)]; linarith
      · have hy_le : y ≤ θ₀ - h := by
          by_contra hgt; push Not at hgt; exact hgap y hgt hyL hy
        have hy_le2 : y ≤ θ₀ - h - ε := by
          by_contra hgt; push Not at hgt
          have hmem : y ∈ Metric.ball (θ₀ - h) ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
          exact hεball hmem hy
        rw [abs_of_nonneg (by linarith)]; linarith
    have hinf_ge : h + δ / 2 ≤ Metric.infDist (θ₀ - δ) E := by
      exact le_infDist_of_forall hE_ne hfar
    linarith [hmax_all (θ₀ - δ)]
  refine ⟨θ₀ + h, 2 * h, by linarith, by linarith, hright, by convert hleft using 1; ring,
    fun y hy1 hy2 => hgap y (by linarith) hy2, ?_⟩
  intro θ
  -- Since E is closed and nonempty, infDist θ E is attained at some φ ∈ E
  have hcompact : IsCompact (E ∩ Set.Icc (θ - Real.pi) (θ + Real.pi)) :=
    isCompact_Icc.inter_left hE_cl
  have hne_inter : (E ∩ Set.Icc (θ - Real.pi) (θ + Real.pi)).Nonempty := by
    obtain ⟨φ₀, hφ₀⟩ := hE_ne
    set d := ((θ : Real.Angle) - (φ₀ : Real.Angle)).toReal
    have hd_le : |d| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
    have hd_coe : ((θ - d : ℝ) : Real.Angle) = (φ₀ : Real.Angle) := by
      rw [Real.Angle.coe_sub, Real.Angle.coe_toReal, sub_sub_cancel]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hd_coe
    have hmem : θ - d ∈ E := by
      have : θ - d = φ₀ + (k : ℝ) * (2 * Real.pi) := by linarith
      rw [this]; exact (hE_perZ k φ₀).mp hφ₀
    exact ⟨θ - d, hmem, by linarith [(abs_le.mp hd_le).2], by linarith [(abs_le.mp hd_le).1]⟩
  obtain ⟨φ, ⟨hφE, _⟩, hφmin⟩ := hcompact.exists_isMinOn hne_inter
    (show Continuous fun x : ℝ => dist θ x from continuous_const.dist continuous_id).continuousOn
  refine ⟨φ, hφE, ?_⟩
  have hdist_le : dist θ φ ≤ h := by
    -- Show dist θ φ ≤ Metric.infDist θ E (hence ≤ h)
    have hle : dist θ φ ≤ Metric.infDist θ E := by
      refine le_infDist_of_forall hE_ne fun y hy => ?_
      rcases le_or_gt (dist θ y) Real.pi with hle | hgt
      · rw [Real.dist_eq, abs_le] at hle
        exact isMinOn_iff.mp hφmin y ⟨hy, by linarith, by linarith⟩
      · have hle_pi : dist θ φ ≤ Real.pi := by
          obtain ⟨z, hzE, hz1, hz2⟩ := hne_inter
          calc dist θ φ ≤ dist θ z := isMinOn_iff.mp hφmin z ⟨hzE, hz1, hz2⟩
            _ ≤ Real.pi := by rw [Real.dist_eq, abs_le]; constructor <;> linarith
        exact le_of_lt (lt_of_le_of_lt hle_pi hgt)
    exact le_trans hle (hmax_all θ)
  calc distT (θ : Real.Angle) (φ : Real.Angle) ≤ |θ - φ| := distT_coe_le_abs_sub θ φ
    _ = dist θ φ := (Real.dist_eq θ φ).symm
    _ ≤ h := hdist_le
    _ = 2 * h / 2 := by ring

/-- Lemma 2.5 (Pham–Tran–Shen arXiv:2612.00068v1):
For a probability measure `μ` supported on `E ∩ [0, 2π)` (where `E ⊆ ℝ` is closed and `2π`-periodic),
if `∀ θ, (μ {θ}).toReal ≤ α` and `∀ θ ∈ E, ∀ φ ∈ E, ∀ t ∈ [0, π/2],
|(μ (circArc θ t)).toReal - (μ (circArc φ t)).toReal| ≤ δ`, then for ALL `θ : ℝ` and `0 ≤ t ≤ π/2`,
`|(μ (circArc θ t)).toReal - t / π| ≤ 96 * α + 161 * δ`. -/
lemma lem_PTS_2_5 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (E : Set ℝ) (hE_cl : IsClosed E) (hE_per : ∀ x, x ∈ E ↔ x + 2 * Real.pi ∈ E)
    (hsupp0 : μ (Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ = 0)
    (hsuppE : μ (Set.Ico (0 : ℝ) (2 * Real.pi) \ E) = 0)
    {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hatom : ∀ x : ℝ, (μ {x}).toReal ≤ α)
    (hcomp : ∀ θ ∈ E, ∀ φ ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 →
      |(μ (circArc θ t)).toReal - (μ (circArc φ t)).toReal| ≤ δ)
    (θ t : ℝ) (ht0 : 0 ≤ t) (htpi2 : t ≤ Real.pi / 2) :
    |(μ (circArc θ t)).toReal - t / Real.pi| ≤ 96 * α + 161 * δ := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Helper: measure of any measurable set contained in Eᶜ ∩ Ico 0 (2π) is 0
  have hzero_of_disj : ∀ S : Set ℝ, S ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) → Disjoint S E → μ S = 0 := by
    intro S hS hdisj
    apply measure_mono_null _ hsuppE
    intro x hx
    exact ⟨hS hx, Set.disjoint_left.mp hdisj hx⟩
  -- Helper: E is 2π-periodic for all k : ℤ
  have hE_perZ : ∀ (k : ℤ) (x : ℝ), x ∈ E ↔ x + (k : ℝ) * (2 * Real.pi) ∈ E :=
    mem_iff_add_int_mul_two_pi hE_per
  have hE_of_angle : ∀ {x y : ℝ}, (x : Real.Angle) = (y : Real.Angle) → (x ∈ E ↔ y ∈ E) := by
    intro x y hxy
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hxy
    have : x = y + (k : ℝ) * (2 * Real.pi) := by linarith
    rw [this]; exact (hE_perZ k y).symm
  -- E must be nonempty since μ(Ico 0 (2π)) = 1
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : μ (Set.Ico (0 : ℝ) (2 * Real.pi)) = 1 := by
      have := measure_add_measure_compl (μ := μ) (s := Set.Ico (0 : ℝ) (2 * Real.pi)) measurableSet_Ico
      rw [hsupp0, add_zero, measure_univ] at this
      exact this
    have h0 : μ (Set.Ico (0 : ℝ) (2 * Real.pi)) = 0 := by
      simpa [hemp] using hsuppE
    rw [h1] at h0; exact one_ne_zero h0
  -- Case 1: E = Set.univ
  by_cases hE_all : ∀ x : ℝ, x ∈ E
  · apply abs_circArc_sub_avg_le_osc μ hsupp0 ht0 (by linarith)
    intro θ₁ θ₂
    exact le_trans (hcomp θ₁ (hE_all θ₁) θ₂ (hE_all θ₂) t ht0 htpi2) (by linarith)
  push Not at hE_all
  -- Case 2: E is contained in a single angle class ⇒ α ≥ 1
  by_cases hE_two : ∃ a ∈ E, ∃ b ∈ E, (a : Real.Angle) ≠ (b : Real.Angle)
  swap
  · push Not at hE_two
    obtain ⟨a₀, ha₀⟩ := hE_ne
    -- Pick unique representative a₁ ∈ [0, 2π) of (a₀ : Angle)
    set k₀ : ℤ := ⌊a₀ / (2 * Real.pi)⌋
    set a₁ : ℝ := a₀ - (k₀ : ℝ) * (2 * Real.pi)
    have ha₁_mem : a₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      constructor
      · have := (le_div_iff₀ h2pi).mp (Int.floor_le (a₀ / (2 * Real.pi))); linarith
      · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (a₀ / (2 * Real.pi))); linarith
    have ha₁_ang : (a₁ : Real.Angle) = (a₀ : Real.Angle) := by
      apply Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr
      exact ⟨-k₀, by simp only [a₁]; push_cast; ring⟩
    have hsub_sing : Set.Ico (0 : ℝ) (2 * Real.pi) \ {a₁} ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) \ E := by
      intro x ⟨hx, hne⟩
      refine ⟨hx, fun hxE => hne ?_⟩
      have hang : (x : Real.Angle) = (a₁ : Real.Angle) := (hE_two x hxE a₀ ha₀).trans ha₁_ang.symm
      exact eq_of_angle_eq_of_mem_Ico hx ha₁_mem hang
    have hmu1 : (μ {a₁}).toReal = 1 := by
      have h0 : μ (Set.Ico (0 : ℝ) (2 * Real.pi) \ {a₁}) = 0 := measure_mono_null hsub_sing hsuppE
      have htot : μ (Set.Ico (0 : ℝ) (2 * Real.pi)) = 1 := by
        have := measure_add_measure_compl (μ := μ) (s := Set.Ico (0 : ℝ) (2 * Real.pi)) measurableSet_Ico
        rw [hsupp0, add_zero, measure_univ] at this; exact this
      have hunion : {a₁} ∪ (Set.Ico (0 : ℝ) (2 * Real.pi) \ {a₁}) = Set.Ico (0 : ℝ) (2 * Real.pi) :=
        Set.union_diff_cancel (Set.singleton_subset_iff.mpr ha₁_mem)
      have hadd := measure_union (μ := μ)
        (disjoint_sdiff_self_right : Disjoint ({a₁} : Set ℝ) (Set.Ico (0 : ℝ) (2 * Real.pi) \ {a₁}))
        ((measurableSet_Ico (a := (0 : ℝ)) (b := 2 * Real.pi)).diff (measurableSet_singleton a₁))
      rw [hunion, htot, h0, add_zero] at hadd
      rw [← hadd]; simp
    have hα1 : 1 ≤ α := by linarith [hatom a₁]
    have hbound1 : |(μ (circArc θ t)).toReal - t / Real.pi| ≤ 1 := by
      have h1 : 0 ≤ (μ (circArc θ t)).toReal := ENNReal.toReal_nonneg
      have h2 : (μ (circArc θ t)).toReal ≤ 1 := by
        calc (μ (circArc θ t)).toReal ≤ (μ Set.univ).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
          _ = 1 := by simp
      have h3 : 0 ≤ t / Real.pi := div_nonneg ht0 (le_of_lt hpi)
      have h4 : t / Real.pi ≤ 1 := (div_le_one hpi).mpr (by linarith)
      rw [abs_le]; constructor <;> linarith
    linarith
  -- Case 3: E has a longest open gap (b₀ - g, b₀) with 0 < g < 2π
  obtain ⟨b₀, g, hg0, hg2pi, hb₀E, hbgE, hgap, hnear⟩ :=
    exists_longest_gap hE_cl hE_per hE_ne hE_two hE_all
  -- Convenient shorthand for closed arc [a, b] mod 2π when 0 ≤ b - a ≤ 2π:
  let arcIcc : ℝ → ℝ → Set ℝ := fun a b => circArc ((a + b) / 2) ((b - a) / 2)
  have harcIcc_mem : ∀ {a b x : ℝ}, a ≤ b → b - a ≤ 2 * Real.pi →
      (x ∈ arcIcc a b ↔ x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        ∃ y ∈ Set.Icc a b, (x : Real.Angle) = (y : Real.Angle)) := by
    intro a b x hab hle
    simp only [arcIcc, circArc, Set.mem_ofPred_eq]
    rw [distT_le_iff_exists_mem_Icc (by linarith) (by linarith)]
    have h1 : (a + b) / 2 - (b - a) / 2 = a := by ring
    have h2 : (a + b) / 2 + (b - a) / 2 = b := by ring
    rw [h1, h2]
  -- Claim (6): for 0 < s ≤ g / 8, μ(arcIcc (b₀ + s) (b₀ + 2s)) ≤ α + δ
  have hclaim6 : ∀ s : ℝ, 0 < s → s ≤ g / 8 →
      (μ (arcIcc (b₀ + s) (b₀ + 2 * s))).toReal ≤ α + δ := by
    intro s hs0 hs8
    by_cases hmeet : (E ∩ Set.Icc (b₀ + s) (b₀ + 2 * s)).Nonempty
    · obtain ⟨u₀, ⟨hu₀E, hu₀1, hu₀2⟩, hu₀min⟩ :=
        (isCompact_Icc.inter_left hE_cl).exists_isMinOn hmeet continuous_id.continuousOn
      set u := u₀ - b₀ with hu_def
      have hu_ge : s ≤ u := by linarith
      have hu_le : u ≤ 2 * s := by linarith
      have hu_g4 : u ≤ g / 4 := by linarith
      have hu_pi2 : u ≤ Real.pi / 2 := by linarith
      have hbuE : b₀ + u ∈ E := by simpa [u] using hu₀E
      -- Pick unique representative u₁ ∈ Ico 0 (2π) of (b₀ + u : Angle)
      set ku : ℤ := ⌊(b₀ + u) / (2 * Real.pi)⌋
      set u₁ : ℝ := (b₀ + u) - (ku : ℝ) * (2 * Real.pi)
      have hu₁_ang : (u₁ : Real.Angle) = ((b₀ + u : ℝ) : Real.Angle) := by
        apply Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr
        exact ⟨-ku, by simp only [u₁]; push_cast; ring⟩
      -- Show: E ∩ circArc b₀ u ⊆ E ∩ circArc (b₀ + u) u, AND
      -- E ∩ arcIcc (b₀ + s) (b₀ + 2s) ⊆ {u₁} ∪ (circArc (b₀ + u) u \ circArc b₀ u)!
      have hsub1 : (circArc b₀ u ∩ E) ⊆ circArc (b₀ + u) u := by
        intro x ⟨hxArc, hxE⟩
        have hx0 : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := hxArc.1
        obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := (distT_le_iff_exists_mem_Icc (by linarith) (by linarith)).mp hxArc.2
        have hyE : y ∈ E := (hE_of_angle hxy).mp hxE
        have hy_ge : b₀ ≤ y := by
          by_contra hlt; push Not at hlt
          exact hgap y (by linarith) hlt hyE
        refine ⟨hx0, (distT_le_iff_exists_mem_Icc (by linarith) (by linarith)).mpr ?_⟩
        exact ⟨y, ⟨by linarith, by linarith⟩, hxy⟩
      have hsub2 : (arcIcc (b₀ + s) (b₀ + 2 * s) ∩ E) ⊆
          {u₁} ∪ (circArc (b₀ + u) u \ circArc b₀ u) := by
        intro x ⟨hxArc, hxE⟩
        obtain ⟨hx0, y, ⟨hy1, hy2⟩, hxy⟩ := (harcIcc_mem (by linarith) (by linarith)).mp hxArc
        have hyE : y ∈ E := (hE_of_angle hxy).mp hxE
        have hy_ge : b₀ + u ≤ y := by
          have h1 : u₀ ≤ y := isMinOn_iff.mp hu₀min y ⟨hyE, hy1, hy2⟩
          linarith
        rcases eq_or_lt_of_le hy_ge with rfl | hylt
        · left
          rw [Set.mem_singleton_iff]
          have hang : (x : Real.Angle) = (u₁ : Real.Angle) := hxy.trans hu₁_ang.symm
          have hu₁_mem : u₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
            constructor
            · have := (le_div_iff₀ h2pi).mp (Int.floor_le ((b₀ + u) / (2 * Real.pi))); linarith
            · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((b₀ + u) / (2 * Real.pi))); linarith
          exact eq_of_angle_eq_of_mem_Ico hx0 hu₁_mem hang
        · right
          refine ⟨⟨hx0, (distT_le_iff_exists_mem_Icc (by linarith) (by linarith)).mpr
            ⟨y, ⟨by linarith, by linarith⟩, hxy⟩⟩, ?_⟩
          intro hx0u
          -- If x ∈ circArc b₀ u, then distT y b₀ ≤ u, impossible since b₀ + u < y ≤ b₀ + 2u < b₀ + π
          have hd : distT (y : Real.Angle) (b₀ : Real.Angle) ≤ u := by
            rw [← hxy]; exact hx0u.2
          have hd_eq : distT (y : Real.Angle) (b₀ : Real.Angle) = y - b₀ := by
            unfold distT
            rw [← Real.Angle.coe_sub, Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩,
              abs_of_pos (by linarith)]
          linarith
      -- Now measure arithmetic!
      have hmeas_eq : ∀ S : Set ℝ, S ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) → μ (S ∩ E) = μ S := by
        intro S hS
        apply le_antisymm (measure_mono Set.inter_subset_left)
        calc μ S ≤ μ (S ∩ E ∪ (Set.Ico (0 : ℝ) (2 * Real.pi) \ E)) :=
              measure_mono fun x hx => by
                by_cases hxE : x ∈ E
                · exact Or.inl ⟨hx, hxE⟩
                · exact Or.inr ⟨hS hx, hxE⟩
          _ ≤ μ (S ∩ E) + μ (Set.Ico (0 : ℝ) (2 * Real.pi) \ E) := measure_union_le _ _
          _ = μ (S ∩ E) := by rw [hsuppE, add_zero]
      have hle_diff : (μ (circArc (b₀ + u) u \ circArc b₀ u)).toReal ≤
          (μ (circArc (b₀ + u) u)).toReal - (μ (circArc b₀ u)).toReal := by
        have hinc : μ (circArc b₀ u) ≤ μ (circArc (b₀ + u) u ∩ circArc b₀ u) := by
          rw [← hmeas_eq (circArc b₀ u) (fun _ h => h.1)]
          exact measure_mono fun x hx => ⟨hsub1 hx, hx.1⟩
        have hEq_inter : μ (circArc (b₀ + u) u ∩ circArc b₀ u) = μ (circArc b₀ u) :=
          le_antisymm (measure_mono Set.inter_subset_right) hinc
        have hdiff := measure_diff_add_inter (μ := μ) (circArc (b₀ + u) u) (measurableSet_circArc b₀ u)
        rw [hEq_inter] at hdiff
        have hreal := congrArg ENNReal.toReal hdiff
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
        linarith
      have hcomp_u := (abs_le.mp (hcomp (b₀ + u) hbuE b₀ hb₀E u (by linarith) hu_pi2)).2
      have hmain : μ (arcIcc (b₀ + s) (b₀ + 2 * s)) ≤
          μ {u₁} + μ (circArc (b₀ + u) u \ circArc b₀ u) := by
        rw [← hmeas_eq (arcIcc (b₀ + s) (b₀ + 2 * s)) (fun _ h => h.1)]
        exact le_trans (measure_mono hsub2) (measure_union_le _ _)
      have hmainR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmain
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hmainR
      linarith [hatom u₁]
    · -- Disjoint from E ⇒ measure 0
      rw [Set.not_nonempty_iff_eq_empty] at hmeet
      have h0 : μ (arcIcc (b₀ + s) (b₀ + 2 * s)) = 0 := by
        apply hzero_of_disj _ (fun _ h => h.1)
        rw [Set.disjoint_left]
        intro x hxArc hxE
        obtain ⟨_, y, hyIcc, hxy⟩ := (harcIcc_mem (by linarith) (by linarith)).mp hxArc
        have hyE : y ∈ E := (hE_of_angle hxy).mp hxE
        have : y ∈ E ∩ Set.Icc (b₀ + s) (b₀ + 2 * s) := ⟨hyE, hyIcc⟩
        rw [hmeet] at this; exact this
      rw [h0]; simp; linarith
  -- Bound μ(circArc b₀ (g / 8)) ≤ 3α + 4δ
  have hb₀_g8 : (μ (circArc b₀ (g / 8))).toReal ≤ 3 * α + 4 * δ := by
    have hne_g8 : (E ∩ Set.Icc b₀ (b₀ + g / 8)).Nonempty := ⟨b₀, hb₀E, le_rfl, by linarith⟩
    obtain ⟨s₀, ⟨hs₀E, hs₀1, hs₀2⟩, hs₀max⟩ :=
      (isCompact_Icc.inter_left hE_cl).exists_isMaxOn hne_g8 continuous_id.continuousOn
    set s := s₀ - b₀ with hs_def
    have hs0 : 0 ≤ s := by linarith
    have hs8 : s ≤ g / 8 := by linarith
    have hmeas_eq : ∀ S : Set ℝ, S ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) → μ (S ∩ E) = μ S := by
      intro S hS
      apply le_antisymm (measure_mono Set.inter_subset_left)
      calc μ S ≤ μ (S ∩ E ∪ (Set.Ico (0 : ℝ) (2 * Real.pi) \ E)) :=
            measure_mono fun x hx => by
              by_cases hxE : x ∈ E
              · exact Or.inl ⟨hx, hxE⟩
              · exact Or.inr ⟨hS hx, hxE⟩
        _ ≤ μ (S ∩ E) + μ (Set.Ico (0 : ℝ) (2 * Real.pi) \ E) := measure_union_le _ _
        _ = μ (S ∩ E) := by rw [hsuppE, add_zero]
    rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
    · -- s = 0 ⇒ E ∩ [b₀ - g/8, b₀ + g/8] = {b₀}
      set kb : ℤ := ⌊b₀ / (2 * Real.pi)⌋
      set b₁ : ℝ := b₀ - (kb : ℝ) * (2 * Real.pi)
      have hb₁_mem : b₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
        constructor
        · have := (le_div_iff₀ h2pi).mp (Int.floor_le (b₀ / (2 * Real.pi))); linarith
        · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (b₀ / (2 * Real.pi))); linarith
      have hb₁_ang : (b₁ : Real.Angle) = (b₀ : Real.Angle) := by
        apply Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr
        exact ⟨-kb, by simp only [b₁]; push_cast; ring⟩
      have hsub : circArc b₀ (g / 8) ∩ E ⊆ {b₁} := by
        intro x ⟨hxArc, hxE⟩
        obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := (distT_le_iff_exists_mem_Icc (by linarith) (by linarith)).mp hxArc.2
        have hyE : y ∈ E := (hE_of_angle hxy).mp hxE
        have hy_ge : b₀ ≤ y := by
          by_contra hlt; push Not at hlt; exact hgap y (by linarith) hlt hyE
        have hy_le : y ≤ b₀ := by
          have h1 : y ≤ s₀ := isMaxOn_iff.mp hs₀max y ⟨hyE, hy_ge, hy2⟩
          linarith
        have hy_eq : y = b₀ := le_antisymm hy_le hy_ge
        rw [Set.mem_singleton_iff]
        have hang : (x : Real.Angle) = (b₁ : Real.Angle) := by rw [hxy, hy_eq, hb₁_ang]
        exact eq_of_angle_eq_of_mem_Ico hxArc.1 hb₁_mem hang
      have hle : μ (circArc b₀ (g / 8)) ≤ μ {b₁} := by
        rw [← hmeas_eq (circArc b₀ (g / 8)) (fun _ h => h.1)]
        exact measure_mono hsub
      have hleR := ENNReal.toReal_mono (measure_ne_top _ _) hle
      linarith [hatom b₁]
    · -- s > 0: cover circArc (b₀ + s) (s/2) by arcIcc (b₀ + s/2) (b₀ + s) ∪ arcIcc (b₀ + s) (b₀ + 2s)
      have hbsE : b₀ + s ∈ E := by simpa [s] using hs₀E
      have hcov1 : circArc (b₀ + s) (s / 2) ⊆
          arcIcc (b₀ + s / 2) (b₀ + 2 * (s / 2)) ∪ arcIcc (b₀ + s) (b₀ + 2 * s) := by
        intro x hx
        obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := (distT_le_iff_exists_mem_Icc (by linarith) (by linarith)).mp hx.2
        rcases le_or_gt y (b₀ + s) with hyL | hyR
        · left; exact (harcIcc_mem (by linarith) (by linarith)).mpr ⟨hx.1, y, ⟨by linarith, by linarith⟩, hxy⟩
        · right; exact (harcIcc_mem (by linarith) (by linarith)).mpr ⟨hx.1, y, ⟨by linarith, by linarith⟩, hxy⟩
      have h1 : (μ (circArc (b₀ + s) (s / 2))).toReal ≤ 2 * α + 2 * δ := by
        have hmu := le_trans (measure_mono (μ := μ) hcov1) (measure_union_le _ _)
        have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hR
        linarith [hclaim6 (s / 2) (by linarith) (by linarith), hclaim6 s hs_pos hs8]
      have hcomp_s := (abs_le.mp (hcomp b₀ hb₀E (b₀ + s) hbsE (s / 2) (by linarith) (by linarith))).2
      have h2 : (μ (circArc b₀ (s / 2))).toReal ≤ 2 * α + 3 * δ := by linarith
      have hcov2 : circArc b₀ (g / 8) ∩ E ⊆
          circArc b₀ (s / 2) ∪ arcIcc (b₀ + s / 2) (b₀ + 2 * (s / 2)) := by
        intro x ⟨hxArc, hxE⟩
        obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := (distT_le_iff_exists_mem_Icc (by linarith) (by linarith)).mp hxArc.2
        have hyE : y ∈ E := (hE_of_angle hxy).mp hxE
        have hy_ge : b₀ ≤ y := by
          by_contra hlt; push Not at hlt; exact hgap y (by linarith) hlt hyE
        have hy_le : y ≤ b₀ + s := by
          have h1 : y ≤ s₀ := isMaxOn_iff.mp hs₀max y ⟨hyE, hy_ge, hy2⟩
          linarith
        rcases le_or_gt y (b₀ + s / 2) with hyL | hyR
        · left; exact ⟨hxArc.1, (distT_le_iff_exists_mem_Icc (by linarith) (by linarith)).mpr
            ⟨y, ⟨by linarith, hyL⟩, hxy⟩⟩
        · right; exact (harcIcc_mem (by linarith) (by linarith)).mpr
            ⟨hxArc.1, y, ⟨by linarith, by linarith⟩, hxy⟩
      have hmu2 : μ (circArc b₀ (g / 8)) ≤
          μ (circArc b₀ (s / 2)) + μ (arcIcc (b₀ + s / 2) (b₀ + 2 * (s / 2))) := by
        rw [← hmeas_eq (circArc b₀ (g / 8)) (fun _ h => h.1)]
        exact le_trans (measure_mono hcov2) (measure_union_le _ _)
      have hR2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu2
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hR2
      linarith [hclaim6 (s / 2) (by linarith) (by linarith)]
  -- Bound μ(circArc φ (g / 8)) ≤ 3α + 5δ for any φ ∈ E
  have hφ_g8 : ∀ φ ∈ E, (μ (circArc φ (g / 8))).toReal ≤ 3 * α + 5 * δ := by
    intro φ hφE
    have hcomp_φ := (abs_le.mp (hcomp φ hφE b₀ hb₀E (g / 8) (by linarith) (by linarith))).2
    linarith
  -- Bound μ(circArc ψ (g / 2)) ≤ 8 * (3α + 5δ) for ANY ψ : ℝ
  have hψ_g2 : ∀ ψ : ℝ, (μ (circArc ψ (g / 2))).toReal ≤ 8 * (3 * α + 5 * δ) := by
    intro ψ
    -- Cover circArc ψ (g / 2) by 8 sub-arcs of radius g / 16
    let center : Fin 8 → ℝ := fun k => ψ - g / 2 + (2 * (k : ℝ) + 1) * (g / 16)
    have hcov : circArc ψ (g / 2) ⊆ ⋃ k : Fin 8, circArc (center k) (g / 16) := by
      intro x hx
      obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := (distT_le_iff_exists_mem_Icc (by linarith) (by linarith)).mp hx.2
      -- Find k ∈ Fin 8 with |y - center k| ≤ g / 16
      set idx : ℕ := min 7 ⌊(y - (ψ - g / 2)) / (g / 8)⌋₊
      have hidx_lt : idx < 8 := by omega
      refine Set.mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, hx.1,
        (distT_le_iff_exists_mem_Icc (by linarith) (by linarith)).mpr ⟨y, ?_, hxy⟩⟩
      have hg8 : (0 : ℝ) < g / 8 := by positivity
      have hq_nn : 0 ≤ (y - (ψ - g / 2)) / (g / 8) := div_nonneg (by linarith) (le_of_lt hg8)
      have hq_le : (y - (ψ - g / 2)) / (g / 8) ≤ 8 := (div_le_iff₀ hg8).mpr (by linarith)
      by_cases hfl : ⌊(y - (ψ - g / 2)) / (g / 8)⌋₊ < 8
      · have hidx_eq : idx = ⌊(y - (ψ - g / 2)) / (g / 8)⌋₊ := min_eq_right (by omega)
        have hlo : (idx : ℝ) ≤ (y - (ψ - g / 2)) / (g / 8) := by
          rw [hidx_eq]; exact Nat.floor_le hq_nn
        have hhi : (y - (ψ - g / 2)) / (g / 8) < (idx : ℝ) + 1 := by
          rw [hidx_eq]; exact Nat.lt_floor_add_one _
        have hlo' := (le_div_iff₀ hg8).mp hlo
        have hhi' := (div_lt_iff₀ hg8).mp hhi
        simp only [center]; constructor <;> linarith
      · have hfl8 : 8 ≤ ⌊(y - (ψ - g / 2)) / (g / 8)⌋₊ := by omega
        have hidx_eq : idx = 7 := min_eq_left (by omega)
        have hge8 : (8 : ℝ) ≤ (y - (ψ - g / 2)) / (g / 8) :=
          le_trans (by exact_mod_cast hfl8) (Nat.floor_le hq_nn)
        have hy_eq : y = ψ + g / 2 := by
          have := (le_div_iff₀ hg8).mp hge8; linarith
        simp only [center, hidx_eq]; constructor <;> linarith
    have hsub_each : ∀ k : Fin 8, (μ (circArc (center k) (g / 16))).toReal ≤ 3 * α + 5 * δ := by
      intro k
      by_cases hmeet : (circArc (center k) (g / 16) ∩ E).Nonempty
      · obtain ⟨φ, hφArc, hφE⟩ := hmeet
        have hsub : circArc (center k) (g / 16) ⊆ circArc φ (g / 8) := by
          intro x hx
          refine ⟨hx.1, ?_⟩
          calc distT (x : Real.Angle) (φ : Real.Angle)
              ≤ distT (x : Real.Angle) (center k : Real.Angle) +
                distT (center k : Real.Angle) (φ : Real.Angle) := distT_triangle _ _ _
            _ ≤ g / 16 + g / 16 := add_le_add hx.2 (by rw [distT_comm]; exact hφArc.2)
            _ = g / 8 := by ring
        exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) (hφ_g8 φ hφE)
      · rw [Set.not_nonempty_iff_eq_empty] at hmeet
        have h0 : μ (circArc (center k) (g / 16)) = 0 :=
          hzero_of_disj _ (fun _ h => h.1) (Set.disjoint_iff_inter_eq_empty.mpr hmeet)
        rw [h0]; simp; linarith
    have hmu : μ (circArc ψ (g / 2)) ≤ ∑ k : Fin 8, μ (circArc (center k) (g / 16)) :=
      le_trans (measure_mono hcov) (measure_iUnion_fintype_le _ _)
    have hR := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ => measure_ne_top _ _) hmu
    rw [ENNReal.toReal_sum fun k _ => measure_ne_top _ _] at hR
    calc (μ (circArc ψ (g / 2))).toReal
        ≤ ∑ k : Fin 8, (μ (circArc (center k) (g / 16))).toReal := hR
      _ ≤ ∑ _k : Fin 8, (3 * α + 5 * δ) := Finset.sum_le_sum fun k _ => hsub_each k
      _ = 8 * (3 * α + 5 * δ) := by simp <;> ring
  -- Step 5: For any ψ : ℝ, pick φ ∈ E with distT ψ φ ≤ g / 2; then
  -- |μ(circArc ψ t) - μ(circArc φ t)| ≤ 16 * (3α + 5δ)
  have hshift : ∀ ψ : ℝ, ∃ φ ∈ E,
      |(μ (circArc ψ t)).toReal - (μ (circArc φ t)).toReal| ≤ 16 * (3 * α + 5 * δ) := by
    intro ψ
    obtain ⟨φ, hφE, hdist⟩ := hnear ψ
    refine ⟨φ, hφE, ?_⟩
    have hdiff1 : circArc ψ t \ circArc φ t ⊆
        circArc (ψ - t) (g / 2) ∪ circArc (ψ + t) (g / 2) := by
      intro x ⟨hxψ, hxnot⟩
      have hgt : t < distT (x : Real.Angle) (φ : Real.Angle) := by
        by_contra hle; push Not at hle; exact hxnot ⟨hxψ.1, hle⟩
      have htri := distT_triangle (x : Real.Angle) (ψ : Real.Angle) (φ : Real.Angle)
      have habs : |distT (x : Real.Angle) (ψ : Real.Angle) - t| ≤ g / 2 :=
        abs_le.mpr ⟨by linarith [hxψ.2], by linarith [hxψ.2]⟩
      exact mem_circArc_pm_of_abs_distT_sub_le hxψ.1 habs
    have hdiff2 : circArc φ t \ circArc ψ t ⊆
        circArc (ψ - t) (g / 2) ∪ circArc (ψ + t) (g / 2) := by
      intro x ⟨hxφ, hxnot⟩
      have hgt : t < distT (x : Real.Angle) (ψ : Real.Angle) := by
        by_contra hle; push Not at hle; exact hxnot ⟨hxφ.1, hle⟩
      have htri := distT_triangle (x : Real.Angle) (φ : Real.Angle) (ψ : Real.Angle)
      rw [distT_comm (φ : Real.Angle) (ψ : Real.Angle)] at htri
      have habs : |distT (x : Real.Angle) (ψ : Real.Angle) - t| ≤ g / 2 :=
        abs_le.mpr ⟨by linarith [hxφ.2], by linarith [hxφ.2]⟩
      exact mem_circArc_pm_of_abs_distT_sub_le hxφ.1 habs
    have hub : (μ (circArc (ψ - t) (g / 2) ∪ circArc (ψ + t) (g / 2))).toReal ≤ 16 * (3 * α + 5 * δ) := by
      have hmu := measure_union_le (μ := μ) (circArc (ψ - t) (g / 2)) (circArc (ψ + t) (g / 2))
      have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hR
      linarith [hψ_g2 (ψ - t), hψ_g2 (ψ + t)]
    have hle1 : (μ (circArc ψ t)).toReal - (μ (circArc φ t)).toReal ≤ 16 * (3 * α + 5 * δ) := by
      have hmu : μ (circArc ψ t) ≤ μ (circArc φ t) + μ (circArc ψ t \ circArc φ t) :=
        le_trans (measure_mono fun x hx => by
          by_cases hxφ : x ∈ circArc φ t
          · exact Or.inl hxφ
          · exact Or.inr ⟨hx, hxφ⟩) (measure_union_le _ _)
      have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hR
      have hdR := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (μ := μ) hdiff1)
      linarith
    have hle2 : (μ (circArc φ t)).toReal - (μ (circArc ψ t)).toReal ≤ 16 * (3 * α + 5 * δ) := by
      have hmu : μ (circArc φ t) ≤ μ (circArc ψ t) + μ (circArc φ t \ circArc ψ t) :=
        le_trans (measure_mono fun x hx => by
          by_cases hxψ : x ∈ circArc ψ t
          · exact Or.inl hxψ
          · exact Or.inr ⟨hx, hxψ⟩) (measure_union_le _ _)
      have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hR
      have hdR := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (μ := μ) hdiff2)
      linarith
    exact abs_le.mpr ⟨by linarith, hle1⟩
  -- Step 6: Oscillation over all θ₁, θ₂ : ℝ is ≤ 32 * (3α + 5δ) + δ = 96α + 161δ
  apply abs_circArc_sub_avg_le_osc μ hsupp0 ht0 (by linarith)
  intro θ₁ θ₂
  obtain ⟨φ₁, hφ₁E, h1⟩ := hshift θ₁
  obtain ⟨φ₂, hφ₂E, h2⟩ := hshift θ₂
  have h12 := hcomp φ₁ hφ₁E φ₂ hφ₂E t ht0 htpi2
  have htri : |(μ (circArc θ₁ t)).toReal - (μ (circArc θ₂ t)).toReal| ≤
      |(μ (circArc θ₁ t)).toReal - (μ (circArc φ₁ t)).toReal| +
      |(μ (circArc φ₁ t)).toReal - (μ (circArc φ₂ t)).toReal| +
      |(μ (circArc φ₂ t)).toReal - (μ (circArc θ₂ t)).toReal| := by
    have := abs_sub_le (μ (circArc θ₁ t)).toReal (μ (circArc φ₁ t)).toReal (μ (circArc θ₂ t)).toReal
    have := abs_sub_le (μ (circArc φ₁ t)).toReal (μ (circArc φ₂ t)).toReal (μ (circArc θ₂ t)).toReal
    linarith
  rw [abs_sub_comm (μ (circArc φ₂ t)).toReal] at htri
  linarith

end Erdos655.PTS
