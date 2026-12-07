module

public import Erdos655.PTS.Qual
public import Erdos655.Hypotheses

@[expose] public section

open Filter Finset EuclideanGeometry MeasureTheory Topology
open scoped ENNReal

namespace Erdos655.PTS

/-!
# Pham–Tran–Shen (arXiv:2612.00068v1) — qualitative Corollary 1.3 (`HypPTSq`)

Normalize by `x ↦ L⁻¹ · e^{-iψ} (x - b)`, apply `qual_finite`, read the angular distribution
function off the weak limit (portmanteau), and match the sorted angles to a regular `n`-gon with
`finite_quantile_matching`.
-/

/-! ### Rotation and normalization -/

/-- Rotation by `-ψ`. -/
noncomputable def rotm (ψ : ℝ) (v : ℝ²) : ℝ² := c2e (Complex.exp (↑(-ψ) * Complex.I) * e2c v)

lemma rotm_add (ψ : ℝ) (v w : ℝ²) : rotm ψ (v + w) = rotm ψ v + rotm ψ w := by
  unfold rotm; rw [e2c_add, mul_add, c2e_add]

lemma rotm_sub (ψ : ℝ) (v w : ℝ²) : rotm ψ (v - w) = rotm ψ v - rotm ψ w := by
  unfold rotm; rw [e2c_sub, mul_sub, c2e_sub]

lemma rotm_zero (ψ : ℝ) : rotm ψ 0 = 0 := by
  unfold rotm; rw [e2c_zero, mul_zero, c2e_zero]

lemma rotm_smul (ψ c : ℝ) (v : ℝ²) : rotm ψ (c • v) = c • rotm ψ v := by
  unfold rotm; rw [e2c_smul, mul_left_comm, c2e_smul]

lemma dist_rotm (ψ : ℝ) (v w : ℝ²) : dist (rotm ψ v) (rotm ψ w) = dist v w := by
  unfold rotm
  rw [dist_c2e, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← e2c_sub, norm_e2c, dist_eq_norm]

lemma rotm_sum {ι : Type*} (ψ : ℝ) (s : Finset ι) (g : ι → ℝ²) :
    rotm ψ (∑ i ∈ s, g i) = ∑ i ∈ s, rotm ψ (g i) :=
  map_sum (AddMonoidHom.mk' (rotm ψ) (rotm_add ψ)) g s

/-- Normalization `x ↦ L⁻¹ · e^{-iψ} (x - b)`. -/
noncomputable def nf (b : ℝ²) (L ψ : ℝ) (x : ℝ²) : ℝ² := L⁻¹ • rotm ψ (x - b)

lemma dist_nf {b : ℝ²} {L : ℝ} (hL : 0 < L) (ψ : ℝ) (x y : ℝ²) :
    dist (nf b L ψ x) (nf b L ψ y) = L⁻¹ * dist x y := by
  unfold nf
  rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), dist_rotm, dist_sub_right]

lemma nf_injective {b : ℝ²} {L : ℝ} (hL : 0 < L) (ψ : ℝ) : Function.Injective (nf b L ψ) := by
  intro x y h
  have := dist_nf (b := b) hL ψ x y
  rw [h, dist_self] at this
  exact dist_eq_zero.mp (by
    have h2 : L⁻¹ * dist x y = 0 := this.symm
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (inv_ne_zero hL.ne')
    · exact h3)

lemma sum_nf_centroid {P : Finset ℝ²} (hP : P.Nonempty) (L ψ : ℝ) :
    ∑ x ∈ P, nf (centroid P) L ψ x = 0 := by
  unfold nf
  rw [← Finset.smul_sum, ← rotm_sum, Finset.sum_sub_distrib, Finset.sum_const]
  have hc : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
  have : P.card • centroid P = ∑ x ∈ P, x := by
    unfold centroid
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [this, sub_self, rotm_zero, smul_zero]

lemma closedDiskCount_nf {P : Finset ℝ²} {b : ℝ²} {L : ℝ} (hL : 0 < L) (ψ : ℝ) (p : ℝ²) (r : ℝ) :
    closedDiskCount (P.image (nf b L ψ)) (nf b L ψ p) r = closedDiskCount P p (r * L) := by
  classical
  unfold closedDiskCount
  rw [Finset.filter_image, Finset.card_image_of_injective _ (nf_injective hL ψ)]
  congr 1
  apply Finset.filter_congr
  intro q _
  change dist (nf b L ψ q) (nf b L ψ p) ≤ r ↔ dist q p ≤ r * L
  rw [dist_nf hL, inv_mul_le_iff₀ hL, mul_comm]

/-! ### The angle function `ang0` -/

/-- The closed ray `[0, ∞)` along the positive first axis. -/
def Ray0 : Set ℝ² := {v | (e2c v).im = 0 ∧ 0 ≤ (e2c v).re}

lemma ang0_def (x : ℝ²) : ang0 x = if 0 ≤ Complex.arg (e2c x) then Complex.arg (e2c x)
    else Complex.arg (e2c x) + 2 * Real.pi := rfl

lemma ang0_eq_zero_of_mem_ray {x : ℝ²} (hx : x ∈ Ray0) : ang0 x = 0 := by
  have harg : Complex.arg (e2c x) = 0 := Complex.arg_eq_zero_iff.mpr ⟨hx.2, hx.1⟩
  rw [ang0_def, harg]
  simp

lemma ang0_pos_of_not_mem_ray {x : ℝ²} (hx : x ∉ Ray0) : 0 < ang0 x := by
  have h1 := Complex.neg_pi_lt_arg (e2c x)
  rw [ang0_def]
  by_cases ha : 0 ≤ Complex.arg (e2c x)
  · rw [if_pos ha]
    rcases ha.lt_or_eq with h | h
    · exact h
    · exfalso
      have := Complex.arg_eq_zero_iff.mp h.symm
      exact hx ⟨this.2, this.1⟩
  · rw [if_neg ha]
    linarith [Real.pi_pos]

lemma ang0_eq_of_not_mem_ray {x : ℝ²} (hx : x ∉ Ray0) :
    ang0 x = Real.pi + Complex.arg (-(e2c x)) := by
  rw [ang0_def]
  rcases lt_trichotomy (e2c x).im 0 with him | him | him
  · have h1 : Complex.arg (e2c x) < 0 := Complex.arg_neg_iff.mpr him
    rw [if_neg (not_le.mpr h1), Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
    ring
  · have hre : (e2c x).re < 0 := by
      by_contra h
      push Not at h
      exact hx ⟨him, h⟩
    have h1 : Complex.arg (e2c x) = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩
    have h2 : Complex.arg (-(e2c x)) = 0 :=
      Complex.arg_eq_zero_iff.mpr ⟨by rw [Complex.neg_re]; linarith, by rw [Complex.neg_im, him, neg_zero]⟩
    rw [h1, if_pos Real.pi_pos.le, h2, add_zero]
  · have h1 : 0 ≤ Complex.arg (e2c x) := Complex.arg_nonneg_iff.mpr him.le
    rw [if_pos h1, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
    ring

lemma isClosed_ray : IsClosed Ray0 := by
  have hc : Continuous fun v : ℝ² => e2c v := e2cLIE.continuous
  exact (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hc))

lemma continuousAt_ang0 {x : ℝ²} (hx : x ∉ Ray0) : ContinuousAt ang0 x := by
  have hc : Continuous fun v : ℝ² => e2c v := e2cLIE.continuous
  have hslit : -(e2c x) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im]
    by_contra h
    push Not at h
    exact hx ⟨neg_eq_zero.mp h.2, by linarith [h.1]⟩
  have hneg : ContinuousAt (fun y : ℝ² => -(e2c y)) x := hc.neg.continuousAt
  have harg : ContinuousAt (fun y : ℝ² => Complex.arg (-(e2c y))) x :=
    ContinuousAt.comp (g := Complex.arg) (f := fun y : ℝ² => -(e2c y))
      (Complex.continuousAt_arg hslit) hneg
  have hcont : ContinuousAt (fun y : ℝ² => Real.pi + Complex.arg (-(e2c y))) x :=
    continuousAt_const.add harg
  refine hcont.congr ?_
  filter_upwards [isClosed_ray.isOpen_compl.mem_nhds hx] with y hy
  exact (ang0_eq_of_not_mem_ray hy).symm

lemma frontier_sector_subset (t : ℝ) :
    frontier {x : ℝ² | ang0 x ≤ t} ⊆ ang0 ⁻¹' {0, t} := by
  intro x hx
  by_cases hray : x ∈ Ray0
  · exact Or.inl (ang0_eq_zero_of_mem_ray hray)
  · right
    have hc := continuousAt_ang0 hray
    rcases lt_trichotomy (ang0 x) t with hlt | heq | hgt
    · exfalso
      apply hx.2
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset (hc.preimage_mem_nhds (Iio_mem_nhds hlt))
        fun y hy => le_of_lt hy
    · exact heq
    · exfalso
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hx.1 _ (hc.preimage_mem_nhds (Ioi_mem_nhds hgt))
      exact absurd hy2 (not_le.mpr hy1)

lemma unifAngleMeasure_compl : unifAngleMeasure (Set.Ico 0 (2 * Real.pi))ᶜ = 0 := by
  unfold unifAngleMeasure
  rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self,
    measure_empty, smul_zero]

lemma map_ang0_uniformCircle {r : ℝ} (hr : 0 < r) :
    (uniformCircleMeasure r).map ang0 = unifAngleMeasure := by
  unfold uniformCircleMeasure
  rw [Measure.map_map measurable_ang0 (continuous_circleParam r).measurable]
  have hae : (ang0 ∘ circleParam r) =ᵐ[unifAngleMeasure] id := by
    have : ∀ᵐ θ ∂unifAngleMeasure, θ ∈ Set.Ico 0 (2 * Real.pi) := by
      rw [ae_iff]; exact unifAngleMeasure_compl
    filter_upwards [this] with θ hθ
    exact ang0_circleParam hr hθ.1 hθ.2
  rw [Measure.map_congr hae, Measure.map_id]

lemma uniformCircle_preimage_ang0 {s : Set ℝ} (hs : MeasurableSet s) :
    uniformCircleMeasure (1 / 2) (ang0 ⁻¹' s) = unifAngleMeasure s := by
  rw [← Measure.map_apply measurable_ang0 hs, map_ang0_uniformCircle (by norm_num)]

lemma uniformCircle_sector {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2 * Real.pi) :
    uniformCircleMeasure (1 / 2) {x | ang0 x ≤ t} = ENNReal.ofReal (t / (2 * Real.pi)) := by
  have h1 : uniformCircleMeasure (1 / 2) {x | ang0 x ≤ t} = unifAngleMeasure (Set.Iic t) :=
    uniformCircle_preimage_ang0 measurableSet_Iic
  rw [h1]
  unfold unifAngleMeasure
  rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  have hvol : volume (Set.Iic t ∩ Set.Ico 0 (2 * Real.pi)) = ENNReal.ofReal t := by
    apply le_antisymm
    · calc volume (Set.Iic t ∩ Set.Ico 0 (2 * Real.pi)) ≤ volume (Set.Icc 0 t) :=
            measure_mono fun x hx => ⟨hx.2.1, hx.1⟩
        _ = ENNReal.ofReal t := by rw [Real.volume_Icc, sub_zero]
    · calc ENNReal.ofReal t = volume (Set.Ico 0 t) := by rw [Real.volume_Ico, sub_zero]
        _ ≤ volume (Set.Iic t ∩ Set.Ico 0 (2 * Real.pi)) :=
            measure_mono fun x hx => ⟨le_of_lt hx.2, hx.1, lt_of_lt_of_le hx.2 ht⟩
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

lemma uniformCircle_frontier_sector (t : ℝ) :
    uniformCircleMeasure (1 / 2) (frontier {x : ℝ² | ang0 x ≤ t}) = 0 := by
  apply measure_mono_null (frontier_sector_subset t)
  rw [uniformCircle_preimage_ang0 (Set.toFinite _).measurableSet]
  unfold unifAngleMeasure
  rw [Measure.smul_apply, Measure.restrict_apply (Set.toFinite _).measurableSet,
    measure_mono_null Set.inter_subset_left ((Set.toFinite ({0, t} : Set ℝ)).measure_zero volume),
    smul_zero]

/-- The angular distribution function converges at every `t ∈ [0, 2π]`. -/
lemma cdf_tendsto {A : ℕ → Finset ℝ²} (hA_ne : ∀ j, (A j).Nonempty)
    (hW : Tendsto (β := ProbabilityMeasure ℝ²)
      (fun j => (⟨unifMeas (A j), unifMeas_isProb (hA_ne j)⟩ : ProbabilityMeasure ℝ²)) atTop
      (𝓝 ⟨uniformCircleMeasure (1 / 2), inferInstance⟩))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2 * Real.pi) :
    Tendsto (fun j => (((A j).filter (fun p => ang0 p ≤ t)).card : ℝ) / (A j).card) atTop
      (𝓝 (t / (2 * Real.pi))) := by
  classical
  have h1 : Tendsto (fun j => unifMeas (A j) {x : ℝ² | ang0 x ≤ t}) atTop
      (𝓝 (uniformCircleMeasure (1 / 2) {x : ℝ² | ang0 x ≤ t})) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW
      (uniformCircle_frontier_sector t)
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  rw [uniformCircle_sector ht0 ht, ENNReal.toReal_ofReal (by positivity)] at h2
  refine h2.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [unifMeas_toReal]
  congr 3

/-- A monotone function close to `t / 2π` on a grid is uniformly close. -/
lemma unif_of_grid {F : ℝ → ℝ} (hmono : Monotone F) {M : ℕ} (hM : 0 < M) {D : ℝ}
    (hgrid : ∀ i ≤ M, |F (2 * Real.pi * i / M) - i / M| ≤ D) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * Real.pi) : |F t - t / (2 * Real.pi)| ≤ D + 1 / M := by
  have hpi := Real.pi_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set s : ℝ := t * M / (2 * Real.pi) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsM : s ≤ M := by
    rw [hs, div_le_iff₀ (by positivity)]
    nlinarith
  have hts : t / (2 * Real.pi) = s / M := by rw [hs]; field_simp
  have htk : ∀ x : ℝ, 2 * Real.pi * x / M ≤ t ↔ x ≤ s := by
    intro x
    rw [hs, div_le_iff₀ hMr, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  set k := ⌊s⌋₊ with hk
  have hk1 : (k : ℝ) ≤ s := Nat.floor_le hs0
  have hk2 : s < k + 1 := Nat.lt_floor_add_one s
  have hkM : k ≤ M := by
    have : (k : ℝ) ≤ M := hk1.trans hsM
    exact_mod_cast this
  rw [hts, abs_le]
  constructor
  · have h1 := hmono ((htk k).mpr hk1)
    have h2 := (abs_le.mp (hgrid k hkM)).1
    have h3 : s / M - 1 / M ≤ k / M := by
      rw [div_sub_div_same, div_le_div_iff_of_pos_right hMr]
      linarith
    linarith
  · rcases Nat.lt_or_ge k M with hlt | hge
    · have hk1M : k + 1 ≤ M := hlt
      have hgk1 : t ≤ 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / M := by
        rw [hs] at hk2
        rw [le_div_iff₀ hMr]
        push_cast
        rw [div_lt_iff₀ (by positivity)] at hk2
        linarith
      have h1 := hmono hgk1
      have h2 := (abs_le.mp (hgrid (k + 1) hk1M)).2
      have h3 : ((k + 1 : ℕ) : ℝ) / M ≤ s / M + 1 / M := by
        rw [← add_div, div_le_div_iff_of_pos_right hMr]
        push_cast
        linarith
      linarith
    · have hkM' : k = M := le_antisymm hkM hge
      have hsM' : s = M := le_antisymm hsM (by rw [hkM'] at hk1; exact hk1)
      have ht2 : t = 2 * Real.pi * (M : ℝ) / M := by
        rw [mul_div_assoc, div_self hMr.ne', mul_one]
        rw [hs] at hsM'
        field_simp at hsM'
        linarith
      have h2 := (abs_le.mp (hgrid M le_rfl)).2
      rw [hsM', ← ht2] at *
      have : (0 : ℝ) ≤ 1 / M := by positivity
      linarith

/-! ### Matching sorted angles to a regular polygon -/

lemma dist_circleParam_radius (r r' θ : ℝ) :
    dist (circleParam r θ) (circleParam r' θ) = |r - r'| := by
  unfold circleParam
  rw [dist_c2e, dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

lemma dist_circleParam_angle {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) :
    dist (circleParam r θ) (circleParam r φ) ≤ r * |θ - φ| := by
  unfold circleParam
  have hsplit : Complex.exp (↑θ * Complex.I) - Complex.exp (↑φ * Complex.I) =
      Complex.exp (↑φ * Complex.I) * (Complex.exp (Complex.I * ↑(θ - φ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [dist_c2e, dist_eq_norm, ← mul_sub, hsplit, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, one_mul]
  apply mul_le_mul_of_nonneg_left _ hr
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - φ)
  rwa [Real.norm_eq_abs] at this

lemma matching_of_cdf {A : Finset ℝ²} (hA : A.Nonempty) {ρ D : ℝ} (hD : 0 ≤ D)
    (hrad : ∀ p ∈ A, |‖p‖ - 1 / 2| ≤ ρ) (hpos : ∀ p ∈ A, 0 < ‖p‖)
    (hray : ∀ p ∈ A, p ∉ Ray0)
    (hcdf : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      |((A.filter (fun p => ang0 p ≤ t)).card : ℝ) / A.card - t / (2 * Real.pi)| ≤ D) :
    ∃ e : Fin A.card ≃ A, ∀ i : Fin A.card,
      dist (e i : ℝ²) (circleParam (1 / 2) (2 * Real.pi * ((i : ℝ) + 1 / 2) / A.card)) ≤
        ρ + Real.pi * D := by
  classical
  have hn : 1 ≤ A.card := hA.card_pos
  let e₀ : A ≃ Fin A.card := A.equivFin
  let θ' : Fin A.card → ℝ := fun i => ang0 (e₀.symm i)
  let σ := Tuple.sort θ'
  have hmono : Monotone (θ' ∘ σ) := Tuple.monotone_sort θ'
  let e : Fin A.card ≃ A := σ.trans e₀.symm
  have he : ∀ i, (θ' ∘ σ) i = ang0 (e i) := fun i => rfl
  have hrange : ∀ i, (θ' ∘ σ) i ∈ Set.Ioo 0 (2 * Real.pi) := fun i => by
    rw [he]
    exact ⟨ang0_pos_of_not_mem_ray (hray _ (e i).2), (ang0_mem_Ico _).2⟩
  have happrox : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      |((Finset.univ.filter fun i : Fin A.card => (θ' ∘ σ) i ≤ t).card : ℝ) / (A.card : ℝ) -
        t / (2 * Real.pi)| ≤ D := by
    intro t ht
    have hcard : (Finset.univ.filter fun i : Fin A.card => (θ' ∘ σ) i ≤ t).card =
        (A.filter fun p => ang0 p ≤ t).card := by
      apply Finset.card_bij (fun i _ => (e i : ℝ²))
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨(e i).2, by rw [← he]; exact hi.2⟩
      · intro i _ j _ h
        exact e.injective (Subtype.ext h)
      · intro p hp
        obtain ⟨hpA, hpt⟩ := Finset.mem_filter.mp hp
        refine ⟨e.symm ⟨p, hpA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        rw [he, Equiv.apply_symm_apply]
        exact hpt
    rw [hcard]
    exact hcdf t ht
  refine ⟨e, fun i => ?_⟩
  have hq := finite_quantile_matching hn hmono hrange hD happrox i
  rw [he] at hq
  have hpA : (e i : ℝ²) ∈ A := (e i).2
  have hp : circleParam ‖(e i : ℝ²)‖ (ang0 (e i : ℝ²)) = (e i : ℝ²) :=
    circleParam_ang0 (hpos _ hpA) rfl
  calc dist (e i : ℝ²) (circleParam (1 / 2) (2 * Real.pi * ((i : ℝ) + 1 / 2) / A.card))
      ≤ dist (e i : ℝ²) (circleParam (1 / 2) (ang0 (e i : ℝ²))) +
        dist (circleParam (1 / 2) (ang0 (e i : ℝ²)))
          (circleParam (1 / 2) (2 * Real.pi * ((i : ℝ) + 1 / 2) / A.card)) := dist_triangle _ _ _
    _ ≤ ρ + Real.pi * D := by
        apply add_le_add
        · have h := dist_circleParam_radius ‖(e i : ℝ²)‖ (1 / 2) (ang0 (e i : ℝ²))
          rw [hp] at h
          rw [h]; exact hrad _ hpA
        · refine (dist_circleParam_angle (by norm_num) _ _).trans ?_
          have := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
          linarith

/-! ### Normalized polygon vertices and a cut direction -/

lemma nf_vertex {L : ℝ} (hL : 0 < L) (b : ℝ²) (ψ : ℝ) {N : ℕ} (i : Fin N) :
    nf b L ψ (regPolygonVerts b (L / 2) (ψ + Real.pi / N) N i) =
      circleParam (1 / 2) (2 * Real.pi * ((i : ℝ) + 1 / 2) / N) := by
  apply e2c_injective
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have key : ∀ (a c u v : ℂ), a * (Complex.exp u * (c * Complex.exp v)) =
      (a * c) * Complex.exp (u + v) := by
    intros; rw [Complex.exp_add]; ring
  simp only [nf, regPolygonVerts, rotm, circleParam, add_sub_cancel_left, e2c_smul, e2c_c2e]
  rw [key]
  congr 1
  · push_cast
    field_simp
  · congr 1
    push_cast
    ring

lemma smul_not_mem_ray {c : ℝ} (hc : 0 < c) {v : ℝ²} (hv : v ∉ Ray0) : c • v ∉ Ray0 := by
  intro h
  apply hv
  obtain ⟨h1, h2⟩ := h
  rw [e2c_smul, Complex.im_ofReal_mul] at h1
  rw [e2c_smul, Complex.re_ofReal_mul] at h2
  exact ⟨(mul_eq_zero.mp h1).resolve_left hc.ne', (mul_nonneg_iff_of_pos_left hc).mp h2⟩

lemma exists_good_angle (P : Finset ℝ²) (b : ℝ²) :
    ∃ ψ : ℝ, ∀ x ∈ P, x ≠ b → rotm ψ (x - b) ∉ Ray0 := by
  classical
  obtain ⟨ψ, hψI, hψS⟩ := (Set.Icc_infinite (zero_lt_one' ℝ)).exists_notMem_finset
    ((P.filter (· ≠ b)).image fun x => Complex.arg (e2c (x - b)))
  refine ⟨ψ, fun x hx hxb hray => hψS (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxb⟩, ?_⟩)⟩
  show Complex.arg (e2c (x - b)) = ψ
  have hw : e2c (x - b) ≠ 0 := fun h =>
    hxb (sub_eq_zero.mp (e2c_injective (h.trans e2c_zero.symm)))
  obtain ⟨him, hre⟩ := hray
  simp only [rotm, e2c_c2e] at him hre
  set w := e2c (x - b) with hw_def
  set z := Complex.exp (↑(-ψ) * Complex.I) * w with hz_def
  have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hwz : w = Complex.exp (↑ψ * Complex.I) * z := by
    rw [hz_def, ← mul_assoc, ← Complex.exp_add]
    have : (↑ψ * Complex.I + ↑(-ψ) * Complex.I) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, one_mul]
  have hre_pos : 0 < z.re := by
    rcases hre.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hw
      rw [hwz, hzr, ← h]
      simp
  rw [hwz, hzr, mul_comm, Complex.arg_real_mul _ hre_pos, Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor
  · linarith [hψI.1, Real.pi_pos]
  · linarith [hψI.2, Real.pi_gt_three]

end Erdos655.PTS

namespace Erdos655

open Erdos655.PTS

/-- Qualitative Pham–Tran–Shen Corollary 1.3. -/
theorem thm_PTSq : HypPTSq := by
  classical
  intro δ hδ
  by_contra hcon
  push Not at hcon
  have hseq := fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity) j
  choose P k hP using hseq
  have hN : ∀ j, j ≤ (P j).card := fun j => (hP j).1
  have h3 : ∀ j, 3 ≤ (P j).card := fun j => (hP j).2.1
  have hk0 : ∀ j, 0 ≤ k j := fun j => (hP j).2.2.1
  have hk : ∀ j, k j ≤ 1 / ((j : ℝ) + 1) * (P j).card := fun j => (hP j).2.2.2.1
  have hdisc := fun j => (hP j).2.2.2.2.1
  have hbad := fun j => (hP j).2.2.2.2.2
  have hPne : ∀ j, (P j).Nonempty := fun j => Finset.card_pos.mp (by have := h3 j; omega)
  have hL : ∀ j, 0 < Metric.diam (P j : Set ℝ²) := fun j =>
    diam_pos_of_one_lt_card (by have := h3 j; omega)
  choose ψ hψ using fun j => exists_good_angle (P j) (centroid (P j))
  set g : ℕ → ℝ² → ℝ² := fun j => nf (centroid (P j)) (Metric.diam (P j : Set ℝ²)) (ψ j) with hg
  set A : ℕ → Finset ℝ² := fun j => (P j).image (g j) with hA
  have hA_card : ∀ j, (A j).card = (P j).card := fun j =>
    Finset.card_image_of_injective _ (nf_injective (hL j) _)
  have hA_ne : ∀ j, (A j).Nonempty := fun j => (hPne j).image _
  have hA_sum : ∀ j, ∑ x ∈ A j, x = 0 := fun j => by
    simp only [hA]
    rw [Finset.sum_image (fun x _ y _ h => nf_injective (hL j) _ h)]
    exact sum_nf_centroid (hPne j) _ _
  have hA_diam : ∀ j, Metric.diam (A j : Set ℝ²) = 1 := fun j => by
    simp only [hA]
    rw [diam_image_of_dist_eq (inv_nonneg.mpr (hL j).le) (dist_nf (hL j) _),
      inv_mul_cancel₀ (hL j).ne']
  have hA_disc : ∀ j, ∀ p ∈ A j, ∀ q ∈ A j, ∀ r ≥ 0, (closedDiskCount (A j) p r : ℝ) -
      closedDiskCount (A j) q r ≤ 1 / ((j : ℝ) + 1) * (A j).card := by
    intro j p hp q hq r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    have hcnt : ∀ x' r', closedDiskCount (A j) (g j x') r' =
        closedDiskCount (P j) x' (r' * Metric.diam (P j : Set ℝ²)) :=
      fun x' r' => closedDiskCount_nf (hL j) _ x' r'
    rw [hcnt, hcnt, hA_card j]
    have := hdisc j x hx y hy (r * Metric.diam (P j : Set ℝ²)) (mul_nonneg hr (hL j).le)
    linarith [hk j]
  have hκ : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcard : Tendsto (fun j => ((A j).card : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    rw [hA_card j]
    exact_mod_cast hN j
  obtain ⟨φ, _, hHaus, hW⟩ := qual_finite A hA_ne hA_sum hA_diam _ (fun j => by positivity) hκ
    hA_disc hcard
  -- parameters
  have hpi := Real.pi_pos
  set ρ : ℝ := min (δ / 2) (1 / 4) with hρ_def
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 4 * Real.pi / δ < M := exists_nat_gt _
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM0 : 0 < M := by exact_mod_cast hMpos
  set Dg : ℝ := δ / (4 * Real.pi) with hDg
  have hDg0 : 0 < Dg := by positivity
  have h1M : 1 / (M : ℝ) < Dg := by
    rw [hDg, div_lt_div_iff₀ hMpos (by positivity)]
    rw [div_lt_iff₀ hδ] at hM
    linarith
  -- eventually along the subsequence
  have E1 : ∀ᶠ m in atTop, ∀ p ∈ A (φ m), |‖p‖ - 1 / 2| < ρ :=
    (hHaus ρ hρ).mono fun m hm p hp => by
      obtain ⟨q, hq, hd⟩ := hm.1 p hp
      have hq' : ‖q‖ = 1 / 2 := hq
      rw [← hq']
      exact lt_of_le_of_lt (abs_norm_sub_norm_le p q) (by rw [← dist_eq_norm]; exact hd)
  have E2 : ∀ᶠ m in atTop, ∀ i ∈ Finset.range (M + 1),
      |((((A (φ m)).filter (fun p => ang0 p ≤ 2 * Real.pi * i / M)).card : ℝ) / (A (φ m)).card) -
        i / M| < Dg := by
    refine (Filter.eventually_all_finset _).mpr fun i hi => ?_
    have hiM : (i : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have ht0 : 0 ≤ 2 * Real.pi * (i : ℝ) / M := by positivity
    have ht : 2 * Real.pi * (i : ℝ) / M ≤ 2 * Real.pi := by
      rw [div_le_iff₀ hMpos]; nlinarith
    have hlim := cdf_tendsto (A := fun m => A (φ m)) (fun m => hA_ne (φ m)) hW ht0 ht
    have heq : 2 * Real.pi * (i : ℝ) / M / (2 * Real.pi) = i / M := by field_simp
    rw [heq] at hlim
    exact (Metric.tendsto_nhds.mp hlim Dg hDg0).mono fun m hm => by rwa [Real.dist_eq] at hm
  obtain ⟨m, hm1, hm2⟩ := (E1.and E2).exists
  set j := φ m with hj
  -- the hypotheses of the matching lemma
  have hrad : ∀ p ∈ A j, |‖p‖ - 1 / 2| ≤ ρ := fun p hp => (hm1 p hp).le
  have hpos : ∀ p ∈ A j, 0 < ‖p‖ := fun p hp => by
    have h1 := hm1 p hp
    have h2 : ρ ≤ 1 / 4 := min_le_right _ _
    rw [abs_lt] at h1
    linarith
  have hray : ∀ p ∈ A j, p ∉ Ray0 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    by_cases hxb : x = centroid (P j)
    · exfalso
      have := hpos _ hp
      simp only [hg, nf, hxb, sub_self, rotm_zero, smul_zero, norm_zero, lt_irrefl] at this
    · exact smul_not_mem_ray (inv_pos.mpr (hL j)) (hψ j x hx hxb)
  have hcdf : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      |(((A j).filter (fun p => ang0 p ≤ t)).card : ℝ) / (A j).card - t / (2 * Real.pi)| ≤
        Dg + 1 / M := by
    intro t ht
    refine unif_of_grid (F := fun t => (((A j).filter (fun p => ang0 p ≤ t)).card : ℝ) / (A j).card)
      ?_ hM0 (fun i hi => (hm2 i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).le) ht.1 ht.2
    intro a b hab
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, le_trans (Finset.mem_filter.mp hp).2 hab⟩
  obtain ⟨e, he⟩ := matching_of_cdf (hA_ne j) (by positivity) hrad hpos hray hcdf
  -- the bijection and the phase
  set N := (P j).card with hN_def
  set b := centroid (P j) with hb
  set L := Metric.diam (P j : Set ℝ²) with hL_def
  have hgj : ∀ x ∈ P j, g j x ∈ A j := fun x hx => Finset.mem_image_of_mem _ hx
  let G : P j ≃ A j := Equiv.ofBijective (fun x => ⟨g j x, hgj x x.2⟩)
    ⟨fun x y h => Subtype.ext (nf_injective (hL j) _ (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let Φ : P j ≃ Fin N := G.trans (e.symm.trans (finCongr (hA_card j)))
  obtain ⟨x, hx⟩ := hbad j (ψ j + Real.pi / N) Φ
  apply absurd hx
  push Not
  set i := e.symm (G x) with hi
  have hΦ : ((Φ x : Fin N) : ℕ) = (i : ℕ) := by simp [Φ, i, finCongr_apply, Fin.val_cast]
  have hei : (e i : ℝ²) = g j x := by rw [hi, Equiv.apply_symm_apply]; rfl
  have hv := nf_vertex (hL j) b (ψ j) (Φ x)
  have hdist : dist (x : ℝ²) (regPolygonVerts b (L / 2) (ψ j + Real.pi / N) N (Φ x)) =
      L * dist (g j x) (nf b L (ψ j) (regPolygonVerts b (L / 2) (ψ j + Real.pi / N) N (Φ x))) := by
    rw [hg]
    simp only
    rw [dist_nf (hL j), ← mul_assoc, mul_inv_cancel₀ (hL j).ne', one_mul]
  rw [hdist, hv, ← hei]
  have hbound := he i
  have hcast : 2 * Real.pi * ((((Φ x : Fin N) : ℕ) : ℝ) + 1 / 2) / (N : ℝ) =
      2 * Real.pi * ((i : ℝ) + 1 / 2) / ((A j).card : ℝ) := by
    have hc : (N : ℝ) = ((A j).card : ℝ) := by rw [hN_def]; exact_mod_cast (hA_card j).symm
    rw [hΦ, hc]
  rw [hcast]
  have hfin : ρ + Real.pi * (Dg + 1 / M) ≤ δ := by
    have h1 : ρ ≤ δ / 2 := min_le_left _ _
    have h2 : Real.pi * (Dg + 1 / M) ≤ Real.pi * (2 * Dg) :=
      mul_le_mul_of_nonneg_left (by linarith) hpi.le
    have h3 : Real.pi * (2 * Dg) = δ / 2 := by rw [hDg]; field_simp; ring
    linarith
  calc L * dist (e i : ℝ²) (circleParam (1 / 2) (2 * Real.pi * ((i : ℝ) + 1 / 2) / (A j).card))
      ≤ L * (ρ + Real.pi * (Dg + 1 / M)) := mul_le_mul_of_nonneg_left hbound (hL j).le
    _ ≤ L * δ := mul_le_mul_of_nonneg_left hfin (hL j).le
    _ = δ * L := mul_comm _ _

end Erdos655
