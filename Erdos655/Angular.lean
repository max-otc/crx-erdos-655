module

public import Erdos655.Setup

@[expose] public section

open Filter Finset EuclideanGeometry

namespace Erdos655

/-! ### Section 4.1–4.3: Degenerate sources, orientation selection, and rich motions -/

/-- 2D cross product `[x, y] = x₀ y₁ - x₁ y₀`. -/
def cross2 (x y : ℝ²) : ℝ := x 0 * y 1 - x 1 * y 0

lemma cross2_antisymm (x y : ℝ²) : cross2 y x = -cross2 x y := by
  unfold cross2; ring

lemma cross2_self (x : ℝ²) : cross2 x x = 0 := by
  unfold cross2; ring

lemma cross2_eq_im_conj_mul (x y : ℝ²) :
    cross2 x y = (starRingEnd ℂ (e2c x) * e2c y).im := by
  simp [cross2, e2c]
  ring

lemma cross2_c2e_rot {u : ℂ} (hu : ‖u‖ = 1) (x y : ℝ²) :
    cross2 (c2e (u * e2c x)) (c2e (u * e2c y)) = cross2 x y := by
  rw [cross2_eq_im_conj_mul, cross2_eq_im_conj_mul, e2c_c2e, e2c_c2e]
  have h1 : starRingEnd ℂ (u * e2c x) * (u * e2c y) =
      (starRingEnd ℂ u * u) * (starRingEnd ℂ (e2c x) * e2c y) := by
    rw [map_mul]; ring
  have h2 : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  rw [h1, h2, one_mul]

lemma cross2_add_left (x y z : ℝ²) : cross2 (x + y) z = cross2 x z + cross2 y z := by
  unfold cross2; simp; ring

lemma cross2_add_right (x y z : ℝ²) : cross2 x (y + z) = cross2 x y + cross2 x z := by
  unfold cross2; simp; ring

lemma abs_cross2_le (x y : ℝ²) : |cross2 x y| ≤ ‖x‖ * ‖y‖ := by
  rw [cross2_eq_im_conj_mul]
  calc |(starRingEnd ℂ (e2c x) * e2c y).im|
      ≤ ‖starRingEnd ℂ (e2c x) * e2c y‖ := Complex.abs_im_le_norm _
    _ = ‖starRingEnd ℂ (e2c x)‖ * ‖e2c y‖ := norm_mul _ _
    _ = ‖e2c x‖ * ‖e2c y‖ := by rw [Complex.norm_conj]
    _ = ‖x‖ * ‖y‖ := by rw [norm_e2c, norm_e2c]

/-- Angle `Δ(p₁, p₂) ∈ [0, π]` between vectors `p₁` and `p₂`. -/
noncomputable def angleBetween (p₁ p₂ : ℝ²) : ℝ :=
  distT (angOf p₁) (angOf p₂)

lemma angleBetween_nonneg (p₁ p₂ : ℝ²) : 0 ≤ angleBetween p₁ p₂ := distT_nonneg _ _

lemma angleBetween_le_pi (p₁ p₂ : ℝ²) : angleBetween p₁ p₂ ≤ Real.pi := distT_le_pi _ _

lemma angleBetween_comm (p₁ p₂ : ℝ²) : angleBetween p₁ p₂ = angleBetween p₂ p₁ := distT_comm _ _

lemma cos_angleBetween (p₁ p₂ : ℝ²) :
    Real.cos (angleBetween p₁ p₂) = Real.cos (Complex.arg (e2c p₁) - Complex.arg (e2c p₂)) := by
  unfold angleBetween distT angOf
  rw [Real.cos_abs, Real.Angle.cos_toReal, ← Real.Angle.coe_sub, Real.Angle.cos_coe]

lemma dist_sq_eq_law_of_cosines (p₁ p₂ : ℝ²) :
    dist p₁ p₂ ^ 2 = ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 - 2 * ‖p₁‖ * ‖p₂‖ * Real.cos (angleBetween p₁ p₂) := by
  rw [← dist_e2c, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  have h1 := Complex.norm_mul_exp_arg_mul_I (e2c p₁)
  have h2 := Complex.norm_mul_exp_arg_mul_I (e2c p₂)
  rw [norm_e2c] at h1 h2
  have hr1 : (e2c p₁).re = ‖p₁‖ * Real.cos (Complex.arg (e2c p₁)) := by
    have := congrArg Complex.re h1
    simpa [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
  have hi1 : (e2c p₁).im = ‖p₁‖ * Real.sin (Complex.arg (e2c p₁)) := by
    have := congrArg Complex.im h1
    simpa [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
  have hr2 : (e2c p₂).re = ‖p₂‖ * Real.cos (Complex.arg (e2c p₂)) := by
    have := congrArg Complex.re h2
    simpa [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
  have hi2 : (e2c p₂).im = ‖p₂‖ * Real.sin (Complex.arg (e2c p₂)) := by
    have := congrArg Complex.im h2
    simpa [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
  simp only [Complex.sub_re, Complex.sub_im, hr1, hi1, hr2, hi2]
  rw [cos_angleBetween, Real.cos_sub]
  have hsc1 := Real.cos_sq_add_sin_sq (Complex.arg (e2c p₁))
  have hsc2 := Real.cos_sq_add_sin_sq (Complex.arg (e2c p₂))
  nlinarith

lemma cross2_eq_norm_mul_sin (p₁ p₂ : ℝ²) :
    cross2 p₁ p₂ = ‖p₁‖ * ‖p₂‖ * Real.sin (Complex.arg (e2c p₂) - Complex.arg (e2c p₁)) := by
  have h1 := Complex.norm_mul_exp_arg_mul_I (e2c p₁)
  have h2 := Complex.norm_mul_exp_arg_mul_I (e2c p₂)
  rw [norm_e2c] at h1 h2
  have hr1 : p₁ 0 = ‖p₁‖ * Real.cos (Complex.arg (e2c p₁)) := by
    have := congrArg Complex.re h1
    simpa [e2c, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
  have hi1 : p₁ 1 = ‖p₁‖ * Real.sin (Complex.arg (e2c p₁)) := by
    have := congrArg Complex.im h1
    simpa [e2c, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
  have hr2 : p₂ 0 = ‖p₂‖ * Real.cos (Complex.arg (e2c p₂)) := by
    have := congrArg Complex.re h2
    simpa [e2c, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
  have hi2 : p₂ 1 = ‖p₂‖ * Real.sin (Complex.arg (e2c p₂)) := by
    have := congrArg Complex.im h2
    simpa [e2c, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
  unfold cross2
  rw [hr1, hi1, hr2, hi2, Real.sin_sub]
  ring

lemma abs_cross2_eq_norm_mul_sin_angleBetween (p₁ p₂ : ℝ²) :
    |cross2 p₁ p₂| = ‖p₁‖ * ‖p₂‖ * Real.sin (angleBetween p₁ p₂) := by
  rw [cross2_eq_norm_mul_sin, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (norm_nonneg _)]
  congr 1
  have hsin_eq : |Real.sin (Complex.arg (e2c p₂) - Complex.arg (e2c p₁))| =
      |Real.sin (angleBetween p₁ p₂)| := by
    unfold angleBetween distT angOf
    set θ := (((Complex.arg (e2c p₁) : Real.Angle) - (Complex.arg (e2c p₂) : Real.Angle))).toReal
    have hsin_abs : |Real.sin (|θ|)| = |Real.sin θ| := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, abs_neg]
    rw [hsin_abs, Real.Angle.sin_toReal, ← Real.Angle.coe_sub, Real.Angle.sin_coe,
      show Complex.arg (e2c p₁) - Complex.arg (e2c p₂) = -(Complex.arg (e2c p₂) - Complex.arg (e2c p₁)) by ring,
      Real.sin_neg, abs_neg]
  rw [hsin_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (angleBetween_nonneg _ _) (angleBetween_le_pi _ _))]

/-- The key cosine difference inequality on `[0, π]`:
for `0 ≤ a ≤ b ≤ π`, `cos a - cos b ≥ 2 (b - a)² / π²`. -/
lemma cos_sub_cos_ge_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    2 * (b - a) ^ 2 / Real.pi ^ 2 ≤ Real.cos a - Real.cos b := by
  have htrig : Real.cos a - Real.cos b = 2 * Real.sin ((a + b) / 2) * Real.sin ((b - a) / 2) := by
    have hneg : Real.sin ((a - b) / 2) = -Real.sin ((b - a) / 2) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [Real.cos_sub_cos, hneg]; ring
  rw [htrig]
  have h1 : 0 ≤ (b - a) / 2 := by linarith
  have h2 : (b - a) / 2 ≤ Real.pi / 2 := by linarith
  have hsin_ba : (2 / Real.pi) * ((b - a) / 2) ≤ Real.sin ((b - a) / 2) :=
    Real.mul_le_sin h1 h2
  have hsin_ab : Real.sin ((b - a) / 2) ≤ Real.sin ((a + b) / 2) := by
    by_cases hmid : (a + b) / 2 ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid (by linarith)
    · push Not at hmid
      have hsym : Real.sin ((a + b) / 2) = Real.sin (Real.pi - (a + b) / 2) :=
        (Real.sin_pi_sub _).symm
      rw [hsym]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hnn : 0 ≤ Real.sin ((b - a) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos])
  have hsq : 2 * Real.sin ((b - a) / 2) ^ 2 ≤ 2 * Real.sin ((a + b) / 2) * Real.sin ((b - a) / 2) := by
    nlinarith
  have hpi := Real.pi_pos
  have hlow : (b - a) / Real.pi ≤ Real.sin ((b - a) / 2) := by
    have : (2 / Real.pi) * ((b - a) / 2) = (b - a) / Real.pi := by field_simp [ne_of_gt hpi]
    linarith
  have hlow2 : ((b - a) / Real.pi) ^ 2 ≤ Real.sin ((b - a) / 2) ^ 2 := by
    nlinarith [div_nonneg (sub_nonneg.mpr hab) (le_of_lt hpi)]
  rw [div_pow] at hlow2
  have hrew : 2 * (b - a) ^ 2 / Real.pi ^ 2 = 2 * ((b - a) ^ 2 / Real.pi ^ 2) := by ring
  linarith

/-- Symmetric version on `[0, π]`: `|a - b| ≤ π * √(|cos a - cos b| / 2)`. -/
lemma abs_sub_le_pi_sqrt_cos {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi)
    (hb0 : 0 ≤ b) (hb1 : b ≤ Real.pi) :
    |a - b| ≤ Real.pi * Real.sqrt (|Real.cos a - Real.cos b| / 2) := by
  have hsq : 2 * (a - b) ^ 2 / Real.pi ^ 2 ≤ |Real.cos a - Real.cos b| := by
    rcases le_total a b with hab | hba
    · have h := cos_sub_cos_ge_sq ha0 hab hb1
      have h1 : (a - b) ^ 2 = (b - a) ^ 2 := by ring
      rw [h1]
      exact le_trans h (le_abs_self _)
    · have h := cos_sub_cos_ge_sq hb0 hba ha1
      calc 2 * (a - b) ^ 2 / Real.pi ^ 2 ≤ Real.cos b - Real.cos a := h
        _ ≤ |Real.cos b - Real.cos a| := le_abs_self _
        _ = |Real.cos a - Real.cos b| := abs_sub_comm _ _
  have hpi := Real.pi_pos
  have hsq2 : (|a - b| / Real.pi) ^ 2 ≤ |Real.cos a - Real.cos b| / 2 := by
    rw [div_pow, sq_abs]
    have hrew : 2 * (a - b) ^ 2 / Real.pi ^ 2 = 2 * ((a - b) ^ 2 / Real.pi ^ 2) := by ring
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq2
  rw [Real.sqrt_sq (div_nonneg (abs_nonneg _) (le_of_lt hpi))] at hsqrt
  exact (div_le_iff₀' hpi).mp hsqrt

/-- The finset of energy quadruples `((p₁,p₂),(q₁,q₂))` with equal positive distances. -/
noncomputable def energyPairs (X : Finset ℝ²) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := by
  classical
  exact (X.offDiag ×ˢ X.offDiag).filter fun pq => dist pq.1.1 pq.1.2 = dist pq.2.1 pq.2.2

lemma card_energyPairs (X : Finset ℝ²) : (energyPairs X).card = distEnergy X := rfl

/-- Under `(A2)`, any source `(p₁, p₂)` with `p₁ ≠ p₂` has at most `2 * |X|` targets in `X.offDiag`. -/
lemma card_targets_le {X : Finset ℝ²} (hV : IsValid X) {p₁ p₂ : ℝ²} (hpne : p₁ ≠ p₂) :
    (by classical exact (X.offDiag.filter fun q => dist p₁ p₂ = dist q.1 q.2).card) ≤ 2 * X.card := by
  classical
  have hV' := (isValid_iff_sphereCount_le_two X).mp hV
  have hrpos : 0 < dist p₁ p₂ := dist_pos.mpr hpne
  have hsub : X.offDiag.filter (fun q => dist p₁ p₂ = dist q.1 q.2) ⊆
      X.biUnion (fun q₁ => (X.filter fun q₂ => dist q₁ q₂ = dist p₁ p₂).image fun q₂ => (q₁, q₂)) := by
    intro ⟨q₁, q₂⟩ hq
    obtain ⟨hqoff, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq₁, hq₂, _⟩ := Finset.mem_offDiag.mp hqoff
    exact Finset.mem_biUnion.mpr ⟨q₁, hq₁, Finset.mem_image.mpr ⟨q₂, Finset.mem_filter.mpr ⟨hq₂, hd.symm⟩, rfl⟩⟩
  calc (X.offDiag.filter fun q => dist p₁ p₂ = dist q.1 q.2).card
      ≤ (X.biUnion (fun q₁ => (X.filter fun q₂ => dist q₁ q₂ = dist p₁ p₂).image fun q₂ => (q₁, q₂))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ q₁ ∈ X, ((X.filter fun q₂ => dist q₁ q₂ = dist p₁ p₂).image fun q₂ => (q₁, q₂)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q₁ ∈ X, 2 := by
        apply Finset.sum_le_sum
        intro q₁ hq₁
        exact le_trans Finset.card_image_le (hV' q₁ hq₁ (dist p₁ p₂) hrpos)
    _ = 2 * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Counting energy pairs whose source lies in a subset `S ⊆ X.offDiag`. -/
lemma card_energyPairs_with_source_in {X : Finset ℝ²} (hV : IsValid X)
    (S : Finset (ℝ² × ℝ²)) (hS : S ⊆ X.offDiag) :
    (by classical exact ((energyPairs X).filter fun pq => pq.1 ∈ S).card) ≤ 2 * X.card * S.card := by
  classical
  have hEq : (energyPairs X).filter (fun pq => pq.1 ∈ S) =
      S.biUnion (fun s => (X.offDiag.filter fun q => dist s.1 s.2 = dist q.1 q.2).image fun q => (s, q)) := by
    ext ⟨s, q⟩
    simp only [energyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, hq⟩, hd⟩, hs⟩
      exact ⟨s, hs, q, ⟨hq, hd⟩, rfl, rfl⟩
    · rintro ⟨s', hs', q', ⟨hq', hd⟩, rfl, rfl⟩
      exact ⟨⟨⟨hS hs', hq'⟩, hd⟩, hs'⟩
  rw [hEq]
  calc (S.biUnion (fun s => (X.offDiag.filter fun q => dist s.1 s.2 = dist q.1 q.2).image fun q => (s, q))).card
      ≤ ∑ s ∈ S, ((X.offDiag.filter fun q => dist s.1 s.2 = dist q.1 q.2).image fun q => (s, q)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ S, 2 * X.card := by
        apply Finset.sum_le_sum
        intro s hs
        have hne : s.1 ≠ s.2 := (Finset.mem_offDiag.mp (hS hs)).2.2
        exact le_trans Finset.card_image_le (card_targets_le hV hne)
    _ = 2 * X.card * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Lemma 4.2 (degenerate sources): pairs in `energyPairs X` with `Δ(s) < θ` or `Δ(s) > π - θ`
number at most `4 * n² * (n * (2 * θ + 4 * h) + 1)`. -/
lemma lem_bad {X : Finset ℝ²} (hV : IsValid X) {h θ : ℝ} (hh : h ≤ 1 / 2) (hθ : 0 ≤ θ)
    (φ : X ≃ Fin X.card)
    (hdist : ∀ x : X, dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ h) :
    (((by classical exact ((energyPairs X).filter fun pq =>
      angleBetween pq.1.1 pq.1.2 < θ ∨ Real.pi - θ < angleBetween pq.1.1 pq.1.2).card : ℕ)) : ℝ) ≤
      4 * (X.card : ℝ) ^ 2 * ((X.card : ℝ) * (2 * θ + 4 * h) + 1) := by
  classical
  let S := X.offDiag.filter fun s => angleBetween s.1 s.2 < θ ∨ Real.pi - θ < angleBetween s.1 s.2
  have h1 : ((energyPairs X).filter fun pq =>
        angleBetween pq.1.1 pq.1.2 < θ ∨ Real.pi - θ < angleBetween pq.1.1 pq.1.2) =
      (energyPairs X).filter fun pq => pq.1 ∈ S := by
    ext pq
    simp only [Finset.mem_filter, S, energyPairs, Finset.mem_product]
    tauto
  rw [h1]
  have h2 := card_energyPairs_with_source_in hV S (Finset.filter_subset _ _)
  -- Bound S.card by ∑ p₁ ∈ X, (count of p₂ near angOf p₁ + count near angOf p₁ + π)
  have hSsub : S ⊆ X.biUnion (fun p₁ =>
      ((X.filter fun p₂ => distT (angOf p₂) (angOf p₁) ≤ θ) ∪
       (X.filter fun p₂ => distT (angOf p₂) (angOf p₁ + (Real.pi : Real.Angle)) ≤ θ)).image
      fun p₂ => (p₁, p₂)) := by
    intro ⟨p₁, p₂⟩ hs
    obtain ⟨hoff, hcond⟩ := Finset.mem_filter.mp hs
    obtain ⟨hp₁, hp₂, _⟩ := Finset.mem_offDiag.mp hoff
    refine Finset.mem_biUnion.mpr ⟨p₁, hp₁, Finset.mem_image.mpr ⟨p₂, ?_, rfl⟩⟩
    rcases hcond with hlt | hgt
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hp₂, ?_⟩
      rw [distT_comm]; exact le_of_lt hlt
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hp₂, ?_⟩
      -- If |((ang p₁ - ang p₂).toReal)| > π - θ, then distT (ang p₂) (ang p₁ + π) ≤ θ
      have hdiff : distT (angOf p₂) (angOf p₁ + (Real.pi : Real.Angle)) =
          Real.pi - angleBetween p₁ p₂ := by
        unfold distT angleBetween distT
        set α : Real.Angle := angOf p₁ - angOf p₂
        have hsub : angOf p₂ - (angOf p₁ + (Real.pi : Real.Angle)) = -(α + (Real.pi : Real.Angle)) := by
          simp only [α]; abel
        rw [hsub, Real.Angle.abs_toReal_neg]
        -- For any α : Real.Angle, |(α + π).toReal| = π - |α.toReal|
        set t := α.toReal
        have ht1 : -Real.pi < t := Real.Angle.neg_pi_lt_toReal α
        have ht2 : t ≤ Real.pi := Real.Angle.toReal_le_pi α
        rcases lt_or_ge 0 t with ht0 | ht0
        · have heq : (α + (Real.pi : Real.Angle)).toReal = t - Real.pi := by
            have h1 : α + (Real.pi : Real.Angle) = ((t - Real.pi : ℝ) : Real.Angle) := by
              rw [Real.Angle.coe_sub, Real.Angle.coe_toReal]
              have h2pi : (Real.pi : Real.Angle) + (Real.pi : Real.Angle) = 0 := by
                rw [← Real.Angle.coe_add, ← two_mul, Real.Angle.coe_two_pi]
              calc α + (Real.pi : Real.Angle) = α + (Real.pi : Real.Angle) - 0 := by abel
                _ = α + (Real.pi : Real.Angle) - ((Real.pi : Real.Angle) + (Real.pi : Real.Angle)) := by rw [h2pi]
                _ = α - (Real.pi : Real.Angle) := by abel
            rw [h1, Real.Angle.toReal_coe_eq_self_iff]
            constructor <;> linarith
          rw [heq, abs_of_nonpos (by linarith), abs_of_pos ht0]; ring
        · have heq : (α + (Real.pi : Real.Angle)).toReal = t + Real.pi := by
            have h1 : α + (Real.pi : Real.Angle) = ((t + Real.pi : ℝ) : Real.Angle) := by
              rw [Real.Angle.coe_add, Real.Angle.coe_toReal]
            rw [h1, Real.Angle.toReal_coe_eq_self_iff]
            constructor <;> linarith
          rw [heq, abs_of_pos (by linarith), abs_of_nonpos ht0]; ring
      rw [hdiff]; linarith
  have hS_card : (S.card : ℝ) ≤ 2 * (X.card : ℝ) * ((X.card : ℝ) * (2 * θ + 4 * h) + 1) := by
    let F : ℝ² → Finset (ℝ² × ℝ²) := fun p₁ =>
      ((X.filter fun p₂ => distT (angOf p₂) (angOf p₁) ≤ θ) ∪
       (X.filter fun p₂ => distT (angOf p₂) (angOf p₁ + (Real.pi : Real.Angle)) ≤ θ)).image
      fun p₂ => (p₁, p₂)
    have hnat : S.card ≤ ∑ p₁ ∈ X,
        ((X.filter fun p₂ => distT (angOf p₂) (angOf p₁) ≤ θ).card +
         (X.filter fun p₂ => distT (angOf p₂) (angOf p₁ + (Real.pi : Real.Angle)) ≤ θ).card) := by
      calc S.card
          ≤ (X.biUnion F).card := Finset.card_le_card hSsub
        _ ≤ ∑ p₁ ∈ X, (F p₁).card := Finset.card_biUnion_le
        _ ≤ ∑ p₁ ∈ X, ((X.filter fun p₂ => distT (angOf p₂) (angOf p₁) ≤ θ).card +
             (X.filter fun p₂ => distT (angOf p₂) (angOf p₁ + (Real.pi : Real.Angle)) ≤ θ).card) := by
            apply Finset.sum_le_sum
            intro p₁ _
            exact le_trans Finset.card_image_le (Finset.card_union_le _ _)
    calc (S.card : ℝ)
        ≤ ∑ p₁ ∈ X, (((X.filter fun p₂ => distT (angOf p₂) (angOf p₁) ≤ θ).card : ℝ) +
            ((X.filter fun p₂ => distT (angOf p₂) (angOf p₁ + (Real.pi : Real.Angle)) ≤ θ).card : ℝ)) := by
          exact_mod_cast hnat
      _ ≤ ∑ _p₁ ∈ X, (2 * ((X.card : ℝ) * (2 * θ + 4 * h) + 1)) := by
          apply Finset.sum_le_sum
          intro p₁ _
          have ha := card_in_arc_of_near_polygon hh φ hdist (angOf p₁) hθ
          have hb := card_in_arc_of_near_polygon hh φ hdist (angOf p₁ + (Real.pi : Real.Angle)) hθ
          linarith
      _ = 2 * (X.card : ℝ) * ((X.card : ℝ) * (2 * θ + 4 * h) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc (((energyPairs X).filter fun pq => pq.1 ∈ S).card : ℝ)
      ≤ (2 * X.card * S.card : ℝ) := by exact_mod_cast h2
    _ ≤ 2 * (X.card : ℝ) * (2 * (X.card : ℝ) * ((X.card : ℝ) * (2 * θ + 4 * h) + 1)) := by
        apply mul_le_mul_of_nonneg_left hS_card (by positivity)
    _ = 4 * (X.card : ℝ) ^ 2 * ((X.card : ℝ) * (2 * θ + 4 * h) + 1) := by ring

/-- The unique direct isometry mapping `(p₁, p₂)` to `(q₁, q₂)` when `dist p₁ p₂ = dist q₁ q₂ > 0`. -/
noncomputable def directIsomOfSeg {p₁ p₂ q₁ q₂ : ℝ²} (hp : p₁ ≠ p₂) (hd : dist p₁ p₂ = dist q₁ q₂) :
    DirectIsom where
  rot := (e2c q₂ - e2c q₁) / (e2c p₂ - e2c p₁)
  hrot := by
    have hne : e2c p₂ - e2c p₁ ≠ 0 := by
      intro h; exact hp (e2c_injective (sub_eq_zero.mp h).symm)
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, dist_e2c, dist_e2c, dist_comm p₂ p₁, dist_comm q₂ q₁, hd]
    exact div_self (ne_of_gt (dist_pos.mpr (by intro h; rw [h, dist_self] at hd; exact hp (dist_eq_zero.mp hd))))
  trans := e2c q₁ - ((e2c q₂ - e2c q₁) / (e2c p₂ - e2c p₁)) * e2c p₁

lemma directIsomOfSeg_apply₁ {p₁ p₂ q₁ q₂ : ℝ²} (hp : p₁ ≠ p₂) (hd : dist p₁ p₂ = dist q₁ q₂) :
    (directIsomOfSeg hp hd).apply p₁ = q₁ := by
  apply e2c_injective
  simp [directIsomOfSeg, DirectIsom.apply]

lemma directIsomOfSeg_apply₂ {p₁ p₂ q₁ q₂ : ℝ²} (hp : p₁ ≠ p₂) (hd : dist p₁ p₂ = dist q₁ q₂) :
    (directIsomOfSeg hp hd).apply p₂ = q₂ := by
  have hne : e2c p₂ - e2c p₁ ≠ 0 := by
    intro h; exact hp (e2c_injective (sub_eq_zero.mp h).symm)
  apply e2c_injective
  simp only [directIsomOfSeg, DirectIsom.apply, e2c_c2e]
  field_simp [hne]
  ring

lemma directIsom_unique_of_seg {f g : DirectIsom} {p₁ p₂ : ℝ²} (hp : p₁ ≠ p₂)
    (h1 : f.apply p₁ = g.apply p₁) (h2 : f.apply p₂ = g.apply p₂) : f = g := by
  have hne : e2c p₂ - e2c p₁ ≠ 0 := by
    intro h; exact hp (e2c_injective (sub_eq_zero.mp h).symm)
  have e1 : f.rot * e2c p₁ + f.trans = g.rot * e2c p₁ + g.trans := by
    simpa [DirectIsom.apply] using congrArg e2c h1
  have e2 : f.rot * e2c p₂ + f.trans = g.rot * e2c p₂ + g.trans := by
    simpa [DirectIsom.apply] using congrArg e2c h2
  have hrot : f.rot = g.rot := by
    have : (f.rot - g.rot) * (e2c p₂ - e2c p₁) = 0 := by linear_combination e2 - e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
  have htr : f.trans = g.trans := by
    rw [hrot] at e1; linear_combination e1
  exact DirectIsom.ext hrot htr

/-- Helper for `lem_select`: MVT sharp angle bound from cosine difference. -/
private lemma abs_sub_le_of_cos_sub_le {a b h θ : ℝ}
    (hh0 : 0 ≤ h) (hθ0 : 0 < θ) (_hθ : θ ≤ 1 / 8)
    (ha1 : θ / 2 ≤ a) (ha2 : a ≤ Real.pi - θ / 2)
    (hb1 : θ / 2 ≤ b) (hb2 : b ≤ Real.pi - θ / 2)
    (hcos : |Real.cos a - Real.cos b| ≤ 9 * h) :
    |a - b| ≤ 10 * Real.pi * h / θ := by
  have hpi := Real.pi_pos
  have hmin_ge : θ / 2 ≤ min a b := le_min ha1 hb1
  have hmax_le : max a b ≤ Real.pi - θ / 2 := max_le ha2 hb2
  have hmvt : ∃ ξ ∈ Set.Icc (min a b) (max a b),
      |Real.cos a - Real.cos b| = |Real.sin ξ| * |a - b| := by
    by_cases hab : a = b
    · exact ⟨a, ⟨by simp [hab], by simp [hab]⟩, by simp [hab]⟩
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · obtain ⟨ξ, hξmem, hξeq⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hlt
          (fun x _ => Real.continuous_cos.continuousWithinAt)
          (fun x _ => Real.hasDerivAt_cos x)
        refine ⟨ξ, ⟨by rw [min_eq_left (le_of_lt hlt)]; exact le_of_lt hξmem.1,
          by rw [max_eq_right (le_of_lt hlt)]; exact le_of_lt hξmem.2⟩, ?_⟩
        have h1 : Real.cos b - Real.cos a = -Real.sin ξ * (b - a) := by
          rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))] at hξeq; linarith
        calc |Real.cos a - Real.cos b| = |Real.cos b - Real.cos a| := abs_sub_comm _ _
          _ = |-Real.sin ξ * (b - a)| := by rw [h1]
          _ = |Real.sin ξ| * |b - a| := by rw [abs_mul, abs_neg]
          _ = |Real.sin ξ| * |a - b| := by rw [abs_sub_comm]
      · obtain ⟨ξ, hξmem, hξeq⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hgt
          (fun x _ => Real.continuous_cos.continuousWithinAt)
          (fun x _ => Real.hasDerivAt_cos x)
        refine ⟨ξ, ⟨by rw [min_eq_right (le_of_lt hgt)]; exact le_of_lt hξmem.1,
          by rw [max_eq_left (le_of_lt hgt)]; exact le_of_lt hξmem.2⟩, ?_⟩
        have h1 : Real.cos a - Real.cos b = -Real.sin ξ * (a - b) := by
          rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hgt))] at hξeq; linarith
        calc |Real.cos a - Real.cos b| = |-Real.sin ξ * (a - b)| := by rw [h1]
          _ = |Real.sin ξ| * |a - b| := by rw [abs_mul, abs_neg]
  obtain ⟨ξ, hξ, hξeq⟩ := hmvt
  have hξ1 : θ / 2 ≤ ξ := le_trans hmin_ge hξ.1
  have hξ2 : ξ ≤ Real.pi - θ / 2 := le_trans hξ.2 hmax_le
  have hsinξ : θ / Real.pi ≤ |Real.sin ξ| := by
    have hnn : 0 ≤ Real.sin ξ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [abs_of_nonneg hnn]
    have hge_half : Real.sin (θ / 2) ≤ Real.sin ξ := by
      by_cases hmid : ξ ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid hξ1
      · push Not at hmid
        rw [← Real.sin_pi_sub ξ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hmul := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
    have heq : (2 / Real.pi) * (θ / 2) = θ / Real.pi := by field_simp [ne_of_gt hpi]
    linarith
  have hbound : (θ / Real.pi) * |a - b| ≤ 9 * h := by
    calc (θ / Real.pi) * |a - b| ≤ |Real.sin ξ| * |a - b| :=
          mul_le_mul_of_nonneg_right hsinξ (abs_nonneg _)
      _ = |Real.cos a - Real.cos b| := hξeq.symm
      _ ≤ 9 * h := hcos
  rw [le_div_iff₀ hθ0]
  have h9 : |a - b| * θ ≤ 9 * Real.pi * h := by
    have := mul_le_mul_of_nonneg_left hbound (le_of_lt hpi)
    have hcancel : Real.pi * (θ / Real.pi * |a - b|) = |a - b| * θ := by
      field_simp [ne_of_gt hpi]
    linarith
  have h10 : 9 * Real.pi * h ≤ 10 * Real.pi * h := by
    have : 0 ≤ Real.pi * h := by positivity
    linarith
  linarith

/-- Helper for `lem_select`: annulus distance-cosine approximation. -/
private lemma dist_sq_sub_two_sub_two_cos_le {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 4)
    {x y : ℝ²} (hx : 1 - h ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + h) (hy : 1 - h ≤ ‖y‖ ∧ ‖y‖ ≤ 1 + h) :
    |dist x y ^ 2 - (2 - 2 * Real.cos (angleBetween x y))| ≤ 9 * h := by
  rw [dist_sq_eq_law_of_cosines]
  have hcos_le : |Real.cos (angleBetween x y)| ≤ 1 := Real.abs_cos_le_one _
  have hxsq : |‖x‖ ^ 2 - 1| ≤ 2 * h + h ^ 2 := by rw [abs_le]; constructor <;> nlinarith
  have hysq : |‖y‖ ^ 2 - 1| ≤ 2 * h + h ^ 2 := by rw [abs_le]; constructor <;> nlinarith
  have hprod : |‖x‖ * ‖y‖ - 1| ≤ 2 * h + h ^ 2 := by rw [abs_le]; constructor <;> nlinarith
  have hdiff : ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖x‖ * ‖y‖ * Real.cos (angleBetween x y) -
      (2 - 2 * Real.cos (angleBetween x y)) =
      (‖x‖ ^ 2 - 1) + (‖y‖ ^ 2 - 1) - 2 * (‖x‖ * ‖y‖ - 1) * Real.cos (angleBetween x y) := by ring
  rw [hdiff]
  calc |(‖x‖ ^ 2 - 1) + (‖y‖ ^ 2 - 1) - 2 * (‖x‖ * ‖y‖ - 1) * Real.cos (angleBetween x y)|
      ≤ |(‖x‖ ^ 2 - 1) + (‖y‖ ^ 2 - 1)| + |2 * (‖x‖ * ‖y‖ - 1) * Real.cos (angleBetween x y)| :=
        abs_sub _ _
    _ ≤ |‖x‖ ^ 2 - 1| + |‖y‖ ^ 2 - 1| + 2 * |‖x‖ * ‖y‖ - 1| * |Real.cos (angleBetween x y)| := by
        have := abs_add_le (‖x‖ ^ 2 - 1) (‖y‖ ^ 2 - 1)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
    _ ≤ (2 * h + h ^ 2) + (2 * h + h ^ 2) + 2 * (2 * h + h ^ 2) * 1 := by
        nlinarith [abs_nonneg (‖x‖ * ‖y‖ - 1)]
    _ ≤ 9 * h := by nlinarith

/-- Helper for `lem_select` part (b). -/
private lemma lem_select_part_b {p₁ p₂ q₁ q₂ : ℝ²} {θ : ℝ} (hθ0 : 0 < θ)
    (hp1_pos : 0 < ‖p₁‖) (hp2_pos : 0 < ‖p₂‖) (hq1_pos : 0 < ‖q₁‖) (hq2_pos : 0 < ‖q₂‖)
    (hkept : θ ≤ angleBetween p₁ p₂ ∧ angleBetween p₁ p₂ ≤ Real.pi - θ)
    (hΔq_range : θ / 2 ≤ angleBetween q₁ q₂ ∧ angleBetween q₁ q₂ ≤ Real.pi - θ / 2)
    (hcp_ne : cross2 p₁ p₂ ≠ 0) (hcq_ne : cross2 q₁ q₂ ≠ 0)
    (hopp : cross2 p₁ p₂ * cross2 q₁ q₂ < 0) :
    distT (angOf p₁ + angOf q₁) (angOf p₂ + angOf q₂) ≤ |angleBetween p₁ p₂ - angleBetween q₁ q₂| := by
  have hsign_sin : ∀ x y : ℝ², 0 < ‖x‖ → 0 < ‖y‖ → cross2 x y ≠ 0 →
      (0 < cross2 x y ↔ 0 < (angOf y - angOf x).toReal ∧ (angOf y - angOf x).toReal < Real.pi) := by
    intro x y hx hy _hne
    rw [cross2_eq_norm_mul_sin]
    have hsin_eq : Real.sin (Complex.arg (e2c y) - Complex.arg (e2c x)) =
        Real.sin (angOf y - angOf x).toReal := by
      unfold angOf; rw [Real.Angle.sin_toReal, ← Real.Angle.coe_sub, Real.Angle.sin_coe]
    rw [hsin_eq, mul_pos_iff_of_pos_left (mul_pos hx hy)]
    set t := (angOf y - angOf x).toReal
    have ht1 : -Real.pi < t := Real.Angle.neg_pi_lt_toReal _
    have ht2 : t ≤ Real.pi := Real.Angle.toReal_le_pi _
    constructor
    · intro hpos
      refine ⟨?_, ?_⟩
      · by_contra hle; push Not at hle
        have : Real.sin t ≤ 0 := by
          rw [← neg_neg t, Real.sin_neg]
          exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
        linarith
      · by_contra hge; push Not at hge
        have htpi : t = Real.pi := le_antisymm ht2 hge
        rw [htpi, Real.sin_pi] at hpos; exact lt_irrefl 0 hpos
    · rintro ⟨h1, h2⟩
      exact Real.sin_pos_of_pos_of_lt_pi h1 h2
  set αp := (angOf p₂ - angOf p₁).toReal
  set αq := (angOf q₂ - angOf q₁).toReal
  have habs_p : |αp| = angleBetween p₁ p₂ := by
    unfold αp angleBetween distT; rw [← neg_sub (angOf p₂), Real.Angle.abs_toReal_neg]
  have habs_q : |αq| = angleBetween q₁ q₂ := by
    unfold αq angleBetween distT; rw [← neg_sub (angOf q₂), Real.Angle.abs_toReal_neg]
  have hα_opp : αp + αq = angleBetween p₁ p₂ - angleBetween q₁ q₂ ∨
      αp + αq = -(angleBetween p₁ p₂ - angleBetween q₁ q₂) := by
    have hp_pos_iff := hsign_sin p₁ p₂ hp1_pos hp2_pos hcp_ne
    have hq_pos_iff := hsign_sin q₁ q₂ hq1_pos hq2_pos hcq_ne
    rcases lt_or_gt_of_ne hcp_ne with hcp_neg | hcp_pos'
    · have hcq_pos' : 0 < cross2 q₁ q₂ := pos_of_mul_neg_right hopp (le_of_lt hcp_neg)
      have hq_gt : 0 < αq := (hq_pos_iff.mp hcq_pos').1
      have hp_le : αp ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hltpi : αp < Real.pi := by rw [← habs_p, abs_of_pos hgt] at hkept; linarith
        linarith [hp_pos_iff.mpr ⟨hgt, hltpi⟩]
      rw [abs_of_nonpos hp_le] at habs_p
      rw [abs_of_pos hq_gt] at habs_q
      right; linarith
    · have hcq_neg : cross2 q₁ q₂ < 0 := neg_of_mul_neg_right hopp (le_of_lt hcp_pos')
      have hp_gt : 0 < αp := (hp_pos_iff.mp hcp_pos').1
      have hq_le : αq ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hltpi : αq < Real.pi := by rw [← habs_q, abs_of_pos hgt] at hΔq_range; linarith
        linarith [hq_pos_iff.mpr ⟨hgt, hltpi⟩]
      rw [abs_of_pos hp_gt] at habs_p
      rw [abs_of_nonpos hq_le] at habs_q
      left; linarith
  have hsum_eq : (angOf p₂ + angOf q₂) - (angOf p₁ + angOf q₁) = ((αp + αq : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_toReal]; abel
  have hdist_le : distT (angOf p₁ + angOf q₁) (angOf p₂ + angOf q₂) ≤ |αp + αq| := by
    rw [distT_comm]; unfold distT; rw [hsum_eq]; exact abs_toReal_coe_le_abs _
  have habs_eq : |αp + αq| = |angleBetween p₁ p₂ - angleBetween q₁ q₂| := by
    rcases hα_opp with h | h <;> rw [h]
    rw [abs_neg]
  linarith

/-- Helper for `lem_select` part (c). -/
private lemma lem_select_part_c {h θ : ℝ} (hh : h ≤ 1 / 4) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 8)
    {p₁ p₂ q₁ q₂ : ℝ²} (hp₁ : 1 - h ≤ ‖p₁‖) (hp₂ : 1 - h ≤ ‖p₂‖)
    (hpne : p₁ ≠ p₂) (hd : dist p₁ p₂ = dist q₁ q₂) (hd2 : dist q₁ q₂ ≤ 2)
    (hkept : θ ≤ angleBetween p₁ p₂ ∧ angleBetween p₁ p₂ ≤ Real.pi - θ)
    (hcp_ne : cross2 p₁ p₂ ≠ 0) (hopp : cross2 p₁ p₂ * cross2 q₁ q₂ < 0) :
    θ / 8 ≤ ‖(directIsomOfSeg hpne hd).trans‖ := by
  have hpi := Real.pi_pos
  set f := directIsomOfSeg hpne hd
  have h1 := directIsomOfSeg_apply₁ hpne hd
  have h2 := directIsomOfSeg_apply₂ hpne hd
  set t : ℝ² := c2e f.trans
  set Ap₁ : ℝ² := c2e (f.rot * e2c p₁)
  set Ap₂ : ℝ² := c2e (f.rot * e2c p₂)
  have hq₁_eq : q₁ = Ap₁ + t := by rw [← h1]; simp [f, DirectIsom.apply, Ap₁, t, c2e_add]
  have hq₂_eq : q₂ = Ap₂ + t := by rw [← h2]; simp [f, DirectIsom.apply, Ap₂, t, c2e_add]
  have hcross_id : cross2 q₁ q₂ = cross2 p₁ p₂ + cross2 t (q₂ - q₁) := by
    rw [hq₁_eq, hq₂_eq, cross2_add_left, cross2_add_right, cross2_add_right, cross2_self, add_zero]
    have hrot_inv : cross2 Ap₁ Ap₂ = cross2 p₁ p₂ := cross2_c2e_rot f.hrot p₁ p₂
    have hsub_eq : Ap₂ + t - (Ap₁ + t) = Ap₂ - Ap₁ := by abel
    rw [hsub_eq, hrot_inv]
    have hlin : cross2 Ap₁ t + cross2 t Ap₂ = cross2 t (Ap₂ - Ap₁) := by unfold cross2; simp; ring
    linarith
  have hcross_ge : |cross2 p₁ p₂| ≤ |cross2 t (q₂ - q₁)| := by
    have hdiff : cross2 t (q₂ - q₁) = cross2 q₁ q₂ - cross2 p₁ p₂ := by linarith
    rw [hdiff]
    rcases lt_or_gt_of_ne hcp_ne with hneg | hpos
    · have hqpos : 0 < cross2 q₁ q₂ := pos_of_mul_neg_right hopp (le_of_lt hneg)
      rw [abs_of_neg hneg, abs_of_pos (by linarith)]; linarith
    · have hqneg : cross2 q₁ q₂ < 0 := neg_of_mul_neg_right hopp (le_of_lt hpos)
      rw [abs_of_pos hpos, abs_of_neg (by linarith)]; linarith
  have hcross_up : |cross2 t (q₂ - q₁)| ≤ ‖f.trans‖ * 2 := by
    calc |cross2 t (q₂ - q₁)| ≤ ‖t‖ * ‖q₂ - q₁‖ := abs_cross2_le _ _
      _ = ‖f.trans‖ * dist q₁ q₂ := by rw [norm_c2e, ← dist_eq_norm, dist_comm]
      _ ≤ ‖f.trans‖ * 2 := mul_le_mul_of_nonneg_left hd2 (norm_nonneg _)
  have hcp_low : (9 / 16 : ℝ) * (2 * θ / Real.pi) ≤ |cross2 p₁ p₂| := by
    rw [abs_cross2_eq_norm_mul_sin_angleBetween]
    have hsin_low : 2 * θ / Real.pi ≤ Real.sin (angleBetween p₁ p₂) := by
      have hmul : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin (le_of_lt hθ0) (by linarith [Real.pi_gt_three])
      have hsin_ge : Real.sin θ ≤ Real.sin (angleBetween p₁ p₂) := by
        by_cases hmid : angleBetween p₁ p₂ ≤ Real.pi / 2
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) hmid hkept.1
        · push Not at hmid
          rw [← Real.sin_pi_sub (angleBetween p₁ p₂)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith) (by linarith)
      have heq : (2 / Real.pi) * θ = 2 * θ / Real.pi := by ring
      linarith
    have h916 : (9 / 16 : ℝ) ≤ ‖p₁‖ * ‖p₂‖ := by nlinarith
    have hsin_nn : 0 ≤ 2 * θ / Real.pi := by positivity
    nlinarith
  have htheta_low : θ / 4 ≤ (9 / 16 : ℝ) * (2 * θ / Real.pi) := by
    have : (9 / 16 : ℝ) * (2 * θ / Real.pi) = (9 / 8) * (θ / Real.pi) := by ring
    rw [this]
    have : θ / 4 < θ / Real.pi := div_lt_div_of_pos_left hθ0 hpi Real.pi_lt_four
    linarith
  linarith

/-- Lemma 4.3 (selection of one orientation):
if `s = (p₁, p₂)` is kept (`Δ(s) ∈ [θ, π - θ]`) and `|q₁ - q₂| = |p₁ - p₂| ≤ 2`,
with all four points in the annulus `[1 - h, 1 + h]` (`h ≤ 1/4`, `θ ≤ 1/8`, `6π√h ≤ θ`),
then `[q₁, q₂] ≠ 0`, and when `[p₁, p₂] * [q₁, q₂] < 0` we have (a), (b), (c). -/
lemma lem_select {h θ : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 4) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 8)
    (hsqrt : 6 * Real.pi * Real.sqrt h ≤ θ)
    {p₁ p₂ q₁ q₂ : ℝ²}
    (hp₁ : 1 - h ≤ ‖p₁‖ ∧ ‖p₁‖ ≤ 1 + h) (hp₂ : 1 - h ≤ ‖p₂‖ ∧ ‖p₂‖ ≤ 1 + h)
    (hq₁ : 1 - h ≤ ‖q₁‖ ∧ ‖q₁‖ ≤ 1 + h) (hq₂ : 1 - h ≤ ‖q₂‖ ∧ ‖q₂‖ ≤ 1 + h)
    (hpne : p₁ ≠ p₂) (hd : dist p₁ p₂ = dist q₁ q₂) (hd2 : dist q₁ q₂ ≤ 2)
    (hkept : θ ≤ angleBetween p₁ p₂ ∧ angleBetween p₁ p₂ ≤ Real.pi - θ) :
    cross2 p₁ p₂ ≠ 0 ∧ cross2 q₁ q₂ ≠ 0 ∧
    |angleBetween p₁ p₂ - angleBetween q₁ q₂| ≤ 10 * Real.pi * h / θ ∧
    (θ / 2 ≤ angleBetween q₁ q₂ ∧ angleBetween q₁ q₂ ≤ Real.pi - θ / 2) ∧
    (cross2 p₁ p₂ * cross2 q₁ q₂ < 0 →
      distT (angOf p₁ + angOf q₁) (angOf p₂ + angOf q₂) ≤ 10 * Real.pi * h / θ ∧
      θ / 8 ≤ ‖(directIsomOfSeg hpne hd).trans‖) := by
  have hpi := Real.pi_pos
  have herr_p := dist_sq_sub_two_sub_two_cos_le hh0 hh hp₁ hp₂
  have herr_q := dist_sq_sub_two_sub_two_cos_le hh0 hh hq₁ hq₂
  have hcos_diff : |Real.cos (angleBetween p₁ p₂) - Real.cos (angleBetween q₁ q₂)| ≤ 9 * h := by
    have h1 : 2 * (Real.cos (angleBetween p₁ p₂) - Real.cos (angleBetween q₁ q₂)) =
        (dist p₁ p₂ ^ 2 - (2 - 2 * Real.cos (angleBetween p₁ p₂))) -
        (dist q₁ q₂ ^ 2 - (2 - 2 * Real.cos (angleBetween q₁ q₂))) := by
      rw [hd]; ring
    have h2 : 2 * |Real.cos (angleBetween p₁ p₂) - Real.cos (angleBetween q₁ q₂)| ≤ 18 * h := by
      have : |2 * (Real.cos (angleBetween p₁ p₂) - Real.cos (angleBetween q₁ q₂))| =
          2 * |Real.cos (angleBetween p₁ p₂) - Real.cos (angleBetween q₁ q₂)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [← this, h1]
      exact le_trans (abs_sub _ _) (by linarith only [herr_p, herr_q])
    linarith only [h2]
  have hrough : |angleBetween p₁ p₂ - angleBetween q₁ q₂| ≤ θ / 2 := by
    have h1 := abs_sub_le_pi_sqrt_cos (angleBetween_nonneg p₁ p₂) (angleBetween_le_pi p₁ p₂)
      (angleBetween_nonneg q₁ q₂) (angleBetween_le_pi q₁ q₂)
    have h2 : Real.sqrt (|Real.cos (angleBetween p₁ p₂) - Real.cos (angleBetween q₁ q₂)| / 2) ≤
        Real.sqrt (9 * h / 2) := Real.sqrt_le_sqrt (by linarith only [hcos_diff])
    have h3 : Real.sqrt (9 * h / 2) ≤ 3 * Real.sqrt h := by
      have hsq : 9 * h / 2 ≤ (3 * Real.sqrt h) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hh0]; linarith only [hh0]
      exact (Real.sqrt_le_left (by positivity)).mpr hsq
    calc |angleBetween p₁ p₂ - angleBetween q₁ q₂|
        ≤ Real.pi * Real.sqrt (|Real.cos (angleBetween p₁ p₂) - Real.cos (angleBetween q₁ q₂)| / 2) := h1
      _ ≤ Real.pi * (3 * Real.sqrt h) := mul_le_mul_of_nonneg_left (le_trans h2 h3) (le_of_lt hpi)
      _ ≤ θ / 2 := by linarith only [hsqrt]
  have hΔq_range : θ / 2 ≤ angleBetween q₁ q₂ ∧ angleBetween q₁ q₂ ≤ Real.pi - θ / 2 := by
    rw [abs_le] at hrough
    constructor <;> linarith only [hrough, hkept]
  have hsharp : |angleBetween p₁ p₂ - angleBetween q₁ q₂| ≤ 10 * Real.pi * h / θ :=
    abs_sub_le_of_cos_sub_le hh0 hθ0 hθ (by linarith only [hkept.1, hθ0]) (by linarith only [hkept.2, hθ0])
      hΔq_range.1 hΔq_range.2 hcos_diff
  have hp1_pos : 0 < ‖p₁‖ := by linarith only [hp₁.1, hh]
  have hp2_pos : 0 < ‖p₂‖ := by linarith only [hp₂.1, hh]
  have hq1_pos : 0 < ‖q₁‖ := by linarith only [hq₁.1, hh]
  have hq2_pos : 0 < ‖q₂‖ := by linarith only [hq₂.1, hh]
  have hcp_pos : 0 < |cross2 p₁ p₂| := by
    rw [abs_cross2_eq_norm_mul_sin_angleBetween]
    exact mul_pos (mul_pos hp1_pos hp2_pos)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hkept.1, hθ0]) (by linarith only [hkept.2, hθ0]))
  have hcq_pos : 0 < |cross2 q₁ q₂| := by
    rw [abs_cross2_eq_norm_mul_sin_angleBetween]
    exact mul_pos (mul_pos hq1_pos hq2_pos)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hΔq_range.1, hθ0]) (by linarith only [hΔq_range.2, hθ0]))
  have hcp_ne : cross2 p₁ p₂ ≠ 0 := abs_pos.mp hcp_pos
  have hcq_ne : cross2 q₁ q₂ ≠ 0 := abs_pos.mp hcq_pos
  refine ⟨hcp_ne, hcq_ne, hsharp, hΔq_range, fun hopp => ⟨?_, ?_⟩⟩
  · exact le_trans (lem_select_part_b hθ0 hp1_pos hp2_pos hq1_pos hq2_pos hkept hΔq_range hcp_ne hcq_ne hopp) hsharp
  · exact lem_select_part_c hh hθ0 hθ hp₁.1 hp₂.1 hpne hd hd2 hkept hcp_ne hopp

/-- Kept and selected pairs counted by `Q`. -/
noncomputable def keptSelectedPairs (X : Finset ℝ²) (θ : ℝ) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := by
  classical
  exact (energyPairs X).filter fun pq =>
    θ ≤ angleBetween pq.1.1 pq.1.2 ∧ angleBetween pq.1.1 pq.1.2 ≤ Real.pi - θ ∧
    cross2 pq.1.1 pq.1.2 * cross2 pq.2.1 pq.2.2 < 0

/-- Equation (1): `E ≤ badPairs + 2 * Q`. -/
lemma eq_Esplit {X : Finset ℝ²} {h θ : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 4)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 8) (hsqrt : 6 * Real.pi * Real.sqrt h ≤ θ)
    (hann : ∀ x ∈ X, 1 - h ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + h)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 2) :
    distEnergy X ≤
      (by classical exact ((energyPairs X).filter fun pq =>
        angleBetween pq.1.1 pq.1.2 < θ ∨ Real.pi - θ < angleBetween pq.1.1 pq.1.2).card) +
      2 * (keptSelectedPairs X θ).card := by
  classical
  let bad := (energyPairs X).filter fun pq =>
    angleBetween pq.1.1 pq.1.2 < θ ∨ Real.pi - θ < angleBetween pq.1.1 pq.1.2
  let kept := (energyPairs X).filter fun pq =>
    θ ≤ angleBetween pq.1.1 pq.1.2 ∧ angleBetween pq.1.1 pq.1.2 ≤ Real.pi - θ
  have hcover : energyPairs X ⊆ bad ∪ kept := by
    intro pq hpq
    by_cases h1 : angleBetween pq.1.1 pq.1.2 < θ ∨ Real.pi - θ < angleBetween pq.1.1 pq.1.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpq, h1⟩)
    · push Not at h1
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpq, h1⟩)
  -- Swap involution on target maps non-selected kept pairs into selected kept pairs
  let swapT : (ℝ² × ℝ²) × (ℝ² × ℝ²) → (ℝ² × ℝ²) × (ℝ² × ℝ²) :=
    fun pq => (pq.1, (pq.2.2, pq.2.1))
  have hkept_sub : kept ⊆ keptSelectedPairs X θ ∪ (keptSelectedPairs X θ).image swapT := by
    intro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ hmem
    obtain ⟨hpq, hΔ1, hΔ2⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hprod, hd⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hoffp, hoffq⟩ := Finset.mem_product.mp hprod
    obtain ⟨hp₁, hp₂, hpne⟩ := Finset.mem_offDiag.mp hoffp
    obtain ⟨hq₁, hq₂, hqne⟩ := Finset.mem_offDiag.mp hoffq
    have hsel := lem_select hh0 hh hθ0 hθ hsqrt (hann p₁ hp₁) (hann p₂ hp₂) (hann q₁ hq₁) (hann q₂ hq₂)
      hpne hd (hdiam q₁ hq₁ q₂ hq₂) ⟨hΔ1, hΔ2⟩
    have hprod_ne : cross2 p₁ p₂ * cross2 q₁ q₂ ≠ 0 := mul_ne_zero hsel.1 hsel.2.1
    rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpq, hΔ1, hΔ2, hlt⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨((p₁, p₂), (q₂, q₁)), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨?_, hΔ1, hΔ2, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hoffp,
          Finset.mem_offDiag.mpr ⟨hq₂, hq₁, Ne.symm hqne⟩⟩, ?_⟩
        rw [dist_comm q₂ q₁]; exact hd
      · dsimp only; rw [cross2_antisymm q₁ q₂]; linarith
  have hkept_card : kept.card ≤ 2 * (keptSelectedPairs X θ).card := by
    calc kept.card
        ≤ (keptSelectedPairs X θ ∪ (keptSelectedPairs X θ).image swapT).card := Finset.card_le_card hkept_sub
      _ ≤ (keptSelectedPairs X θ).card + ((keptSelectedPairs X θ).image swapT).card := Finset.card_union_le _ _
      _ ≤ (keptSelectedPairs X θ).card + (keptSelectedPairs X θ).card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * (keptSelectedPairs X θ).card := by ring
  calc distEnergy X = (energyPairs X).card := rfl
    _ ≤ (bad ∪ kept).card := Finset.card_le_card hcover
    _ ≤ bad.card + kept.card := Finset.card_union_le _ _
    _ ≤ bad.card + 2 * (keptSelectedPairs X θ).card := Nat.add_le_add_left hkept_card _

/-- Extract the direct isometry from any element of `energyPairs X` (default `DirectIsom.one` outside). -/
noncomputable def pairIsom (pq : (ℝ² × ℝ²) × (ℝ² × ℝ²)) : DirectIsom := by
  classical
  exact if h : pq.1.1 ≠ pq.1.2 ∧ dist pq.1.1 pq.1.2 = dist pq.2.1 pq.2.2
    then directIsomOfSeg h.1 h.2 else DirectIsom.one

lemma pairIsom_apply_of_mem {X : Finset ℝ²} {pq : (ℝ² × ℝ²) × (ℝ² × ℝ²)}
    (hpq : pq ∈ energyPairs X) :
    (pairIsom pq).apply pq.1.1 = pq.2.1 ∧ (pairIsom pq).apply pq.1.2 = pq.2.2 := by
  classical
  obtain ⟨hprod, hd⟩ := Finset.mem_filter.mp hpq
  have hpne : pq.1.1 ≠ pq.1.2 := (Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).1).2.2
  simp only [pairIsom, hpne, hd, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
  exact ⟨directIsomOfSeg_apply₁ hpne hd, directIsomOfSeg_apply₂ hpne hd⟩

lemma pairIsom_eq_directIsomOfSeg {p₁ p₂ q₁ q₂ : ℝ²} (hp : p₁ ≠ p₂) (hd : dist p₁ p₂ = dist q₁ q₂) :
    pairIsom ((p₁, p₂), (q₁, q₂)) = directIsomOfSeg hp hd := by
  classical
  have hcond : p₁ ≠ p₂ ∧ dist p₁ p₂ = dist q₁ q₂ := ⟨hp, hd⟩
  simp [pairIsom, hcond]

/-- `Q_{≥3}`, `Q_tr`, `Q_rot` partition of `keptSelectedPairs X θ`. -/
noncomputable def Q_ge3 (X : Finset ℝ²) (θ : ℝ) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := by
  classical exact (keptSelectedPairs X θ).filter fun pq => 3 ≤ (pairIsom pq).matchesCount X

noncomputable def Q_tr (X : Finset ℝ²) (θ : ℝ) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := by
  classical exact (keptSelectedPairs X θ).filter fun pq =>
    (pairIsom pq).matchesCount X = 2 ∧ (pairIsom pq).rot = 1

noncomputable def Q_rot (X : Finset ℝ²) (θ : ℝ) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := by
  classical exact (keptSelectedPairs X θ).filter fun pq =>
    (pairIsom pq).matchesCount X = 2 ∧ (pairIsom pq).rot ≠ 1

lemma card_keptSelectedPairs_le_split (X : Finset ℝ²) (θ : ℝ) :
    (keptSelectedPairs X θ).card ≤ (Q_ge3 X θ).card + (Q_tr X θ).card + (Q_rot X θ).card := by
  classical
  have hsub : keptSelectedPairs X θ ⊆ Q_ge3 X θ ∪ Q_tr X θ ∪ Q_rot X θ := by
    intro pq hpq
    have hpqE : pq ∈ energyPairs X := (Finset.mem_filter.mp hpq).1
    have happ := pairIsom_apply_of_mem hpqE
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hpqE
    obtain ⟨hoffp, hoffq⟩ := Finset.mem_product.mp hprod
    obtain ⟨hp₁, hp₂, hpne⟩ := Finset.mem_offDiag.mp hoffp
    obtain ⟨hq₁, hq₂, _⟩ := Finset.mem_offDiag.mp hoffq
    have hge2 : 2 ≤ (pairIsom pq).matchesCount X := by
      unfold DirectIsom.matchesCount
      have h2sub : ({pq.1.1, pq.1.2} : Finset ℝ²) ⊆ X.filter fun p => (pairIsom pq).apply p ∈ X := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hp₁, happ.1 ▸ hq₁⟩
        · exact Finset.mem_filter.mpr ⟨hp₂, happ.2 ▸ hq₂⟩
      calc 2 = ({pq.1.1, pq.1.2} : Finset ℝ²).card := (Finset.card_pair hpne).symm
        _ ≤ _ := Finset.card_le_card h2sub
    by_cases h3 : 3 ≤ (pairIsom pq).matchesCount X
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpq, h3⟩))
    · have h2 : (pairIsom pq).matchesCount X = 2 := by omega
      by_cases hrot : (pairIsom pq).rot = 1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpq, h2, hrot⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpq, h2, hrot⟩)
  calc (keptSelectedPairs X θ).card
      ≤ (Q_ge3 X θ ∪ Q_tr X θ ∪ Q_rot X θ).card := Finset.card_le_card hsub
    _ ≤ (Q_ge3 X θ ∪ Q_tr X θ).card + (Q_rot X θ).card := Finset.card_union_le _ _
    _ ≤ (Q_ge3 X θ).card + (Q_tr X θ).card + (Q_rot X θ).card := Nat.add_le_add_right (Finset.card_union_le _ _) _

/-- Bound on `Q_tr`: at most `2 * n²`. -/
lemma lem_Qtr (X : Finset ℝ²) (θ : ℝ) : (Q_tr X θ).card ≤ 2 * X.card ^ 2 := by
  classical
  -- Group Q_tr by f = pairIsom pq; each such f is a translation determined by some (p, q) ∈ X × X,
  -- so there are ≤ n² translations, and each with matchesCount = 2 has ≤ 2 pairs in Q_tr.
  let F := (Q_tr X θ).image pairIsom
  have hF_le : F.card ≤ X.card ^ 2 := by
    have hsub : F ⊆ (X ×ˢ X).image fun pq => (⟨1, by simp, e2c pq.2 - e2c pq.1⟩ : DirectIsom) := by
      intro f hf
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨hks, _, hrot⟩ := Finset.mem_filter.mp hpq
      have hpqE := (Finset.mem_filter.mp hks).1
      have happ := pairIsom_apply_of_mem hpqE
      obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hpqE
      have hp₁ : pq.1.1 ∈ X := (Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).1).1
      have hq₁ : pq.2.1 ∈ X := (Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).2).1
      refine Finset.mem_image.mpr ⟨(pq.1.1, pq.2.1), Finset.mem_product.mpr ⟨hp₁, hq₁⟩, ?_⟩
      apply DirectIsom.ext
      · exact hrot.symm
      · have h1 := congrArg e2c happ.1
        simp only [DirectIsom.apply, hrot, one_mul, e2c_c2e] at h1
        linear_combination -h1
    calc F.card ≤ ((X ×ˢ X).image _).card := Finset.card_le_card hsub
      _ ≤ (X ×ˢ X).card := Finset.card_image_le
      _ = X.card ^ 2 := by rw [Finset.card_product, sq]
  have hfiber : ∀ f ∈ F, ((Q_tr X θ).filter fun pq => pairIsom pq = f).card ≤ 2 := by
    intro f hf
    obtain ⟨pq₀, hpq₀, rfl⟩ := Finset.mem_image.mp hf
    have hm2 : (pairIsom pq₀).matchesCount X = 2 := (Finset.mem_filter.mp hpq₀).2.1
    let M := X.filter fun p => (pairIsom pq₀).apply p ∈ X
    have hM2 : M.card = 2 := hm2
    have hsub : (Q_tr X θ).filter (fun pq => pairIsom pq = pairIsom pq₀) ⊆
        M.offDiag.image fun s => (s, ((pairIsom pq₀).apply s.1, (pairIsom pq₀).apply s.2)) := by
      intro pq hpq
      obtain ⟨hqt, heq⟩ := Finset.mem_filter.mp hpq
      have hpqE := (Finset.mem_filter.mp (Finset.mem_filter.mp hqt).1).1
      have happ := pairIsom_apply_of_mem hpqE
      rw [heq] at happ
      obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hpqE
      obtain ⟨hp₁, hp₂, hpne⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).1
      obtain ⟨hq₁, hq₂, _⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).2
      refine Finset.mem_image.mpr ⟨pq.1, Finset.mem_offDiag.mpr ⟨?_, ?_, hpne⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hp₁, happ.1 ▸ hq₁⟩
      · exact Finset.mem_filter.mpr ⟨hp₂, happ.2 ▸ hq₂⟩
      · exact Prod.ext rfl (Prod.ext happ.1 happ.2)
    calc ((Q_tr X θ).filter fun pq => pairIsom pq = pairIsom pq₀).card
        ≤ (M.offDiag.image _).card := Finset.card_le_card hsub
      _ ≤ M.offDiag.card := Finset.card_image_le
      _ = 2 := by rw [Finset.offDiag_card, hM2]
  calc (Q_tr X θ).card
      = ∑ f ∈ F, ((Q_tr X θ).filter fun pq => pairIsom pq = f).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext pq
          simp only [F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
          constructor
          · intro h; exact ⟨pairIsom pq, ⟨pq, h, rfl⟩, h, rfl⟩
          · rintro ⟨_, _, h, _⟩; exact h
        · intro f₁ _ f₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro pq h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    _ ≤ ∑ _f ∈ F, 2 := Finset.sum_le_sum hfiber
    _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * X.card ^ 2 := Nat.mul_le_mul_left 2 hF_le

/-- Pure `ℕ` helper: for `a + b = m` with `3 ≤ m`, `m(m - 1) ≤ 3(a(a - 1) + b(b - 1))`. -/
private lemma nat_split_sq_le {a b m : ℕ} (h : a + b = m) (hm : 3 ≤ m) :
    m * (m - 1) ≤ 3 * (a * (a - 1) + b * (b - 1)) := by
  have hcast : ∀ k : ℕ, (k : ℤ) * ((k - 1 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    intro k; cases k with | zero => simp | succ r => push_cast; ring
  have hsumZ : (a : ℤ) + (b : ℤ) = (m : ℤ) := by exact_mod_cast h
  have hmZ : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hz : (m : ℤ) * ((m : ℤ) - 1) ≤
      3 * ((a : ℤ) * ((a : ℤ) - 1) + (b : ℤ) * ((b : ℤ) - 1)) := by
    by_cases h3eq : (m : ℤ) = 3
    · have : (a : ℤ) = 0 ∨ (a : ℤ) = 1 ∨ (a : ℤ) = 2 ∨ (a : ℤ) = 3 := by omega
      rcases this with h0 | h1 | h2 | h3 <;> nlinarith
    · have hm4 : (4 : ℤ) ≤ (m : ℤ) := by omega
      nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  zify
  rw [hcast, hcast, hcast]
  exact hz

/-- Lemma 4.4 (motions with at least three matches):
`Q_{≥3} ≤ 6 * n² * (n * (2 * π * √(35 h / θ) + 4 h) + 1)`. -/
lemma lem_rich {X : Finset ℝ²} (hV : IsValid X) {h θ : ℝ}
    (hh0 : 0 ≤ h) (hh : h ≤ 1 / 4) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 8)
    (hsqrt : 6 * Real.pi * Real.sqrt h ≤ θ)
    (φ : X ≃ Fin X.card)
    (hdist : ∀ x : X, dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ h)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 2) :
    ((Q_ge3 X θ).card : ℝ) ≤
      6 * (X.card : ℝ) ^ 2 *
        ((X.card : ℝ) * (2 * (Real.pi * Real.sqrt (35 * h / θ)) + 4 * h) + 1) := by
  classical
  have hpi := Real.pi_pos
  have hann : ∀ x ∈ X, 1 - h ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + h := by
    intro x hx
    have hnv : ‖unitPolygonVert X.card (φ ⟨x, hx⟩)‖ = 1 := by
      unfold unitPolygonVert regPolygonVerts
      simp only [zero_add, one_smul, norm_c2e]
      exact Complex.norm_exp_ofReal_mul_I _
    have hna := norm_and_ang_of_near_unit hnv (hdist ⟨x, hx⟩) (by linarith)
    exact ⟨hna.1, hna.2.1⟩
  set δ : ℝ := 35 * h / θ
  have hδ0 : 0 ≤ δ := by positivity
  set g : ℝ := Real.pi * Real.sqrt δ
  have hg0 : 0 ≤ g := by positivity
  -- Let ℱ be the set of direct isometries arising from Q_ge3
  let ℱ := (Q_ge3 X θ).image pairIsom
  -- Every f ∈ ℱ has m_f ≥ 3 and ‖f.trans‖ ≥ θ / 8
  have hℱ_props : ∀ f ∈ ℱ, 3 ≤ f.matchesCount X ∧ θ / 8 ≤ ‖f.trans‖ := by
    intro f hf
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hks, hm3⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hpqE, hΔ1, hΔ2, hopp⟩ := Finset.mem_filter.mp hks
    obtain ⟨hprod, hd⟩ := Finset.mem_filter.mp hpqE
    obtain ⟨hoffp, hoffq⟩ := Finset.mem_product.mp hprod
    obtain ⟨hp₁, hp₂, hpne⟩ := Finset.mem_offDiag.mp hoffp
    obtain ⟨hq₁, hq₂, _⟩ := Finset.mem_offDiag.mp hoffq
    have hsel := lem_select hh0 hh hθ0 hθ hsqrt (hann pq.1.1 hp₁) (hann pq.1.2 hp₂)
      (hann pq.2.1 hq₁) (hann pq.2.2 hq₂) hpne hd (hdiam pq.2.1 hq₁ pq.2.2 hq₂) ⟨hΔ1, hΔ2⟩
    refine ⟨hm3, ?_⟩
    rw [pairIsom_eq_directIsomOfSeg hpne hd]
    exact (hsel.2.2.2.2 hopp).2
  -- Step 1: Q_ge3.card ≤ ∑ f ∈ ℱ, m_f * (m_f - 1)
  have hQ_le : (Q_ge3 X θ).card ≤ ∑ f ∈ ℱ, f.matchesCount X * (f.matchesCount X - 1) := by
    calc (Q_ge3 X θ).card
        = ∑ f ∈ ℱ, ((Q_ge3 X θ).filter fun pq => pairIsom pq = f).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext pq
            simp only [ℱ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
            constructor
            · intro h; exact ⟨pairIsom pq, ⟨pq, h, rfl⟩, h, rfl⟩
            · rintro ⟨_, _, h, _⟩; exact h
          · intro f₁ _ f₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro pq h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ ≤ ∑ f ∈ ℱ, f.matchesCount X * (f.matchesCount X - 1) := by
          apply Finset.sum_le_sum
          intro f _
          let M := X.filter fun p => f.apply p ∈ X
          have hsub : (Q_ge3 X θ).filter (fun pq => pairIsom pq = f) ⊆
              M.offDiag.image fun s => (s, (f.apply s.1, f.apply s.2)) := by
            intro pq hpq
            obtain ⟨hq3, heq⟩ := Finset.mem_filter.mp hpq
            have hpqE := (Finset.mem_filter.mp (Finset.mem_filter.mp hq3).1).1
            have happ := pairIsom_apply_of_mem hpqE
            rw [heq] at happ
            obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hpqE
            obtain ⟨hp₁, hp₂, hpne⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).1
            obtain ⟨hq₁, hq₂, _⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).2
            refine Finset.mem_image.mpr ⟨pq.1, Finset.mem_offDiag.mpr ⟨?_, ?_, hpne⟩, ?_⟩
            · exact Finset.mem_filter.mpr ⟨hp₁, happ.1 ▸ hq₁⟩
            · exact Finset.mem_filter.mpr ⟨hp₂, happ.2 ▸ hq₂⟩
            · exact Prod.ext rfl (Prod.ext happ.1 happ.2)
          calc ((Q_ge3 X θ).filter fun pq => pairIsom pq = f).card
              ≤ (M.offDiag.image _).card := Finset.card_le_card hsub
            _ ≤ M.offDiag.card := Finset.card_image_le
            _ = M.card * (M.card - 1) := by
                rw [Finset.offDiag_card, Nat.mul_sub_one]
  -- Step 2: For each f ∈ ℱ, at least m_f * (m_f - 1) / 3 ordered pairs (p₁, p₂) of distinct
  -- matched points have angleBetween p₁ p₂ ≤ g.
  let smallGapPairs := (energyPairs X).filter fun pq => angleBetween pq.1.1 pq.1.2 ≤ g
  have hsmall_count : ∀ f ∈ ℱ,
      f.matchesCount X * (f.matchesCount X - 1) ≤
        3 * ((X.filter fun p => f.apply p ∈ X).offDiag.filter fun s => angleBetween s.1 s.2 ≤ g).card := by
    intro f hf
    obtain ⟨hm3, htr⟩ := hℱ_props f hf
    let M := X.filter fun p => f.apply p ∈ X
    set z : ℝ² := c2e (-(f.rot⁻¹ * f.trans))
    have hz_norm : ‖z‖ = ‖f.trans‖ := by
      rw [norm_c2e, norm_neg, norm_mul, norm_inv, f.hrot, inv_one, one_mul]
    have hz_ge : θ / 8 ≤ ‖z‖ := by linarith
    -- For every p ∈ M, ‖p‖ ∈ [1-h, 1+h] and ‖p - z‖ = ‖f(p)‖ ∈ [1-h, 1+h]
    have hp_pz : ∀ p ∈ M, 1 - h ≤ ‖p‖ ∧ ‖p‖ ≤ 1 + h ∧ 1 - h ≤ ‖p - z‖ ∧ ‖p - z‖ ≤ 1 + h := by
      intro p hp
      obtain ⟨hpX, hfpX⟩ := Finset.mem_filter.mp hp
      have hnorm_fp : ‖f.apply p‖ = ‖p - z‖ := by
        rw [← norm_e2c (f.apply p), ← norm_e2c (p - z), e2c_sub]
        simp only [DirectIsom.apply, e2c_c2e, z]
        have hr := f.rot_ne_zero
        have heq : f.rot * e2c p + f.trans = f.rot * (e2c p - -(f.rot⁻¹ * f.trans)) := by
          field_simp [hr]; ring
        rw [heq, norm_mul, f.hrot, one_mul]
      have h1 := hann p hpX
      have h2 := hann (f.apply p) hfpX
      rw [hnorm_fp] at h2
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    have hM3 : 3 ≤ M.card := hm3
    have hz_le3 : ‖z‖ ≤ 3 := by
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
      have hpp := hp_pz p₀ hp₀
      have htri : ‖z‖ ≤ ‖p₀‖ + ‖p₀ - z‖ := by
        have hzeq : z = p₀ - (p₀ - z) := by abel
        calc ‖z‖ = ‖p₀ - (p₀ - z)‖ := congrArg norm hzeq
          _ ≤ ‖p₀‖ + ‖p₀ - z‖ := norm_sub_le _ _
      linarith
    -- For every p ∈ M, |cos(angleBetween p z) - ‖z‖/2| ≤ δ
    have hcos_p : ∀ p ∈ M, |Real.cos (angleBetween p z) - ‖z‖ / 2| ≤ δ := by
      intro p hp
      have hpp := hp_pz p hp
      have hlaw := dist_sq_eq_law_of_cosines p z
      rw [dist_eq_norm] at hlaw
      -- 2 ‖p‖ ‖z‖ cos ψ = ‖p‖² + ‖z‖² - ‖p - z‖²
      -- so |2 ‖p‖ ‖z‖ cos ψ - ‖z‖²| = |‖p‖² - ‖p - z‖²| ≤ 4h
      have hsq_diff : |‖p‖ ^ 2 - ‖p - z‖ ^ 2| ≤ 4 * h := by
        rw [abs_le]
        have hsum : ‖p‖ + ‖p - z‖ ≤ 2 + 2 * h := by linarith
        have hsub1 : -(2 * h) ≤ ‖p‖ - ‖p - z‖ := by linarith
        have hsub2 : ‖p‖ - ‖p - z‖ ≤ 2 * h := by linarith
        have hfac : ‖p‖ ^ 2 - ‖p - z‖ ^ 2 = (‖p‖ + ‖p - z‖) * (‖p‖ - ‖p - z‖) := by ring
        have hnn : 0 ≤ ‖p‖ + ‖p - z‖ := by linarith
        constructor <;> nlinarith
      have h2pz : |2 * ‖p‖ * ‖z‖ * Real.cos (angleBetween p z) - ‖z‖ ^ 2| ≤ 4 * h := by
        have : 2 * ‖p‖ * ‖z‖ * Real.cos (angleBetween p z) - ‖z‖ ^ 2 = ‖p‖ ^ 2 - ‖p - z‖ ^ 2 := by linarith
        rw [this]; exact hsq_diff
      have hp_pos : 0 < ‖p‖ := by linarith
      have hz_pos : 0 < ‖z‖ := by linarith
      have hid : Real.cos (angleBetween p z) - ‖z‖ / 2 =
          (2 * ‖p‖ * ‖z‖ * Real.cos (angleBetween p z) - ‖z‖ ^ 2) / (2 * ‖p‖ * ‖z‖) +
          (‖z‖ / 2) * (1 / ‖p‖ - 1) := by
        field_simp [ne_of_gt hp_pos, ne_of_gt hz_pos]; ring
      rw [hid]
      have ht1 : |(2 * ‖p‖ * ‖z‖ * Real.cos (angleBetween p z) - ‖z‖ ^ 2) / (2 * ‖p‖ * ‖z‖)| ≤
          32 * h / θ := by
        have hden_pos : 0 < 2 * ‖p‖ * ‖z‖ := by positivity
        rw [abs_div, abs_of_pos hden_pos]
        have hden : (3 / 16 : ℝ) * θ ≤ 2 * ‖p‖ * ‖z‖ := by nlinarith
        have hnum : 4 * h / (2 * ‖p‖ * ‖z‖) ≤ 32 * h / θ := by
          rw [div_le_div_iff₀ hden_pos hθ0]
          nlinarith
        exact le_trans (div_le_div_of_nonneg_right h2pz (le_of_lt hden_pos)) hnum
      have ht2 : |(‖z‖ / 2) * (1 / ‖p‖ - 1)| ≤ 3 * h := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hinv : |1 / ‖p‖ - 1| ≤ 2 * h := by
          have : 1 / ‖p‖ - 1 = (1 - ‖p‖) / ‖p‖ := by field_simp [ne_of_gt hp_pos]
          rw [this, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
          rw [abs_le]; constructor <;> nlinarith
        nlinarith
      have h3h : 3 * h ≤ 3 * h / θ := by
        rw [le_div_iff₀ hθ0]; nlinarith
      calc |(2 * ‖p‖ * ‖z‖ * Real.cos (angleBetween p z) - ‖z‖ ^ 2) / (2 * ‖p‖ * ‖z‖) +
              (‖z‖ / 2) * (1 / ‖p‖ - 1)|
          ≤ |(2 * ‖p‖ * ‖z‖ * Real.cos (angleBetween p z) - ‖z‖ ^ 2) / (2 * ‖p‖ * ‖z‖)| +
            |(‖z‖ / 2) * (1 / ‖p‖ - 1)| := abs_add_le _ _
        _ ≤ 32 * h / θ + 3 * h := add_le_add ht1 ht2
        _ ≤ 32 * h / θ + 3 * h / θ := by linarith
        _ = 35 * h / θ := by ring
    -- Split M into M₊ = {p ∈ M | (angOf p - angOf z).toReal ≥ 0} and M₋ = {p ∈ M | < 0}
    let M₁ := M.filter fun p => 0 ≤ (angOf p - angOf z).toReal
    let M₂ := M.filter fun p => (angOf p - angOf z).toReal < 0
    -- Within M₁ (or M₂), any two points p₁, p₂ have |cos(ψ₁) - cos(ψ₂)| ≤ 2δ,
    -- hence |ψ₁ - ψ₂| ≤ π √(2δ / 2) = π √δ = g, and since both are on the same side of angOf z,
    -- angleBetween p₁ p₂ = |ψ₁ - ψ₂| ≤ g!
    have hside_gap : ∀ {A : Finset ℝ²},
        (A = M₁ ∨ A = M₂) →
        ∀ p₁ ∈ A, ∀ p₂ ∈ A, angleBetween p₁ p₂ ≤ g := by
      intro A hA p₁ hp₁ p₂ hp₂
      have hp₁M : p₁ ∈ M := by rcases hA with rfl | rfl <;> exact (Finset.mem_filter.mp hp₁).1
      have hp₂M : p₂ ∈ M := by rcases hA with rfl | rfl <;> exact (Finset.mem_filter.mp hp₂).1
      have hcos12 : |Real.cos (angleBetween p₁ z) - Real.cos (angleBetween p₂ z)| ≤ 2 * δ := by
        have h1 := hcos_p p₁ hp₁M
        have h2 := hcos_p p₂ hp₂M
        have : Real.cos (angleBetween p₁ z) - Real.cos (angleBetween p₂ z) =
            (Real.cos (angleBetween p₁ z) - ‖z‖ / 2) - (Real.cos (angleBetween p₂ z) - ‖z‖ / 2) := by ring
        rw [this]
        exact le_trans (abs_sub _ _) (by linarith)
      have hψdiff : |angleBetween p₁ z - angleBetween p₂ z| ≤ g := by
        have h1 := abs_sub_le_pi_sqrt_cos (angleBetween_nonneg p₁ z) (angleBetween_le_pi p₁ z)
          (angleBetween_nonneg p₂ z) (angleBetween_le_pi p₂ z)
        have h2 : Real.sqrt (|Real.cos (angleBetween p₁ z) - Real.cos (angleBetween p₂ z)| / 2) ≤
            Real.sqrt δ := Real.sqrt_le_sqrt (by linarith)
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hpi))
      -- On the same side of angOf z, distT (angOf p₁) (angOf p₂) ≤ |angleBetween p₁ z - angleBetween p₂ z|
      set t₁ := (angOf p₁ - angOf z).toReal
      set t₂ := (angOf p₂ - angOf z).toReal
      have hdiff_ang : angOf p₁ - angOf p₂ = ((t₁ - t₂ : ℝ) : Real.Angle) := by
        rw [Real.Angle.coe_sub, Real.Angle.coe_toReal, Real.Angle.coe_toReal]; abel
      have hdist_le : angleBetween p₁ p₂ ≤ |t₁ - t₂| := by
        unfold angleBetween distT
        rw [hdiff_ang]
        exact abs_toReal_coe_le_abs _
      have ht_eq : |t₁ - t₂| = |angleBetween p₁ z - angleBetween p₂ z| := by
        rcases hA with rfl | rfl
        · have ht1 : 0 ≤ t₁ := (Finset.mem_filter.mp hp₁).2
          have ht2 : 0 ≤ t₂ := (Finset.mem_filter.mp hp₂).2
          unfold angleBetween distT
          rw [abs_of_nonneg ht1, abs_of_nonneg ht2]
        · have ht1 : t₁ < 0 := (Finset.mem_filter.mp hp₁).2
          have ht2 : t₂ < 0 := (Finset.mem_filter.mp hp₂).2
          unfold angleBetween distT
          rw [abs_of_neg ht1, abs_of_neg ht2]
          have : -t₁ - -t₂ = -(t₁ - t₂) := by ring
          rw [this, abs_neg]
      linarith
    have hdisj : Disjoint M₁ M₂ := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hunion : M₁ ∪ M₂ = M := by
      ext p; simp only [M₁, M₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt 0 (angOf p - angOf z).toReal with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
    have hcard_sum : M₁.card + M₂.card = M.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    -- Disjoint offDiags of M₁ and M₂ sit inside M.offDiag.filter (angleBetween ≤ g)
    have hoff_disj : Disjoint M₁.offDiag M₂.offDiag := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_offDiag.mp h1).1 (Finset.mem_offDiag.mp h2).1
    have hoff_sub : M₁.offDiag ∪ M₂.offDiag ⊆ M.offDiag.filter fun s => angleBetween s.1 s.2 ≤ g := by
      intro s hs
      rcases Finset.mem_union.mp hs with h1 | h2
      · obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hne⟩,
          hside_gap (Or.inl rfl) s.1 ha s.2 hb⟩
      · obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hne⟩,
          hside_gap (Or.inr rfl) s.1 ha s.2 hb⟩
    have hoff_card : M₁.card * (M₁.card - 1) + M₂.card * (M₂.card - 1) ≤
        (M.offDiag.filter fun s => angleBetween s.1 s.2 ≤ g).card := by
      have h1 := Finset.card_le_card hoff_sub
      rw [Finset.card_union_of_disjoint hoff_disj, Finset.offDiag_card, Finset.offDiag_card,
        ← Nat.mul_sub_one, ← Nat.mul_sub_one] at h1
      exact h1
    have hcomb : M.card * (M.card - 1) ≤ 3 * (M₁.card * (M₁.card - 1) + M₂.card * (M₂.card - 1)) :=
      nat_split_sq_le hcard_sum hM3
    exact le_trans hcomb (Nat.mul_le_mul_left 3 hoff_card)
  -- Step 3: Sum over f ∈ ℱ; the map (f, (p₁,p₂)) ↦ ((p₁,p₂), (f p₁, f p₂)) is injective into smallGapPairs
  have hsum_le : ∑ f ∈ ℱ, ((X.filter fun p => f.apply p ∈ X).offDiag.filter fun s => angleBetween s.1 s.2 ≤ g).card ≤
      smallGapPairs.card := by
    let emb : DirectIsom → Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := fun f =>
      ((X.filter fun p => f.apply p ∈ X).offDiag.filter fun s => angleBetween s.1 s.2 ≤ g).image
        fun s => (s, (f.apply s.1, f.apply s.2))
    have hemb_card : ∀ f ∈ ℱ,
        (emb f).card = ((X.filter fun p => f.apply p ∈ X).offDiag.filter fun s => angleBetween s.1 s.2 ≤ g).card := by
      intro f _
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    have hdisj : Set.PairwiseDisjoint (ℱ : Set DirectIsom) emb := by
      intro f₁ _ f₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq hpq₁ hpq₂
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hpq₁
      obtain ⟨s₂, hs₂, heq⟩ := Finset.mem_image.mp hpq₂
      have hs_eq : s₂ = s₁ := (Prod.mk.inj heq).1
      subst hs_eq
      have hq_eq := (Prod.mk.inj heq).2
      have hpne : s₂.1 ≠ s₂.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hs₁).1).2.2
      exact hne (directIsom_unique_of_seg hpne (Prod.mk.inj hq_eq).1.symm (Prod.mk.inj hq_eq).2.symm)
    have hsub : ℱ.biUnion emb ⊆ smallGapPairs := by
      intro pq hpq
      obtain ⟨f, _, hmem⟩ := Finset.mem_biUnion.mp hpq
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hoff, hgap⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs1, hs2, hne⟩ := Finset.mem_offDiag.mp hoff
      obtain ⟨hp₁X, hfp₁X⟩ := Finset.mem_filter.mp hs1
      obtain ⟨hp₂X, hfp₂X⟩ := Finset.mem_filter.mp hs2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_offDiag.mpr ⟨hp₁X, hp₂X, hne⟩,
         Finset.mem_offDiag.mpr ⟨hfp₁X, hfp₂X, fun h => hne (f.apply_injective h)⟩⟩,
        (f.dist_apply s.1 s.2).symm⟩, hgap⟩
    calc ∑ f ∈ ℱ, ((X.filter fun p => f.apply p ∈ X).offDiag.filter fun s => angleBetween s.1 s.2 ≤ g).card
        = ∑ f ∈ ℱ, (emb f).card := Finset.sum_congr rfl (fun f hf => (hemb_card f hf).symm)
      _ = (ℱ.biUnion emb).card := (Finset.card_biUnion hdisj).symm
      _ ≤ smallGapPairs.card := Finset.card_le_card hsub
  -- Step 4: Bound smallGapPairs.card using arc counts and ≤ 2n targets per source
  let Sgap := X.offDiag.filter fun s => angleBetween s.1 s.2 ≤ g
  have hsmall_eq : smallGapPairs = (energyPairs X).filter fun pq => pq.1 ∈ Sgap := by
    ext pq; simp only [smallGapPairs, Sgap, energyPairs, Finset.mem_filter, Finset.mem_product]; tauto
  have hsmall_le : smallGapPairs.card ≤ 2 * X.card * Sgap.card := by
    rw [hsmall_eq]; exact card_energyPairs_with_source_in hV Sgap (Finset.filter_subset _ _)
  have hSgap_le : (Sgap.card : ℝ) ≤ (X.card : ℝ) * ((X.card : ℝ) * (2 * g + 4 * h) + 1) := by
    have hsub : Sgap ⊆ X.biUnion (fun p₁ => (X.filter fun p₂ => distT (angOf p₂) (angOf p₁) ≤ g).image fun p₂ => (p₁, p₂)) := by
      intro ⟨p₁, p₂⟩ hs
      obtain ⟨hoff, hgap⟩ := Finset.mem_filter.mp hs
      obtain ⟨hp₁, hp₂, _⟩ := Finset.mem_offDiag.mp hoff
      exact Finset.mem_biUnion.mpr ⟨p₁, hp₁, Finset.mem_image.mpr ⟨p₂,
        Finset.mem_filter.mpr ⟨hp₂, by rw [distT_comm]; exact hgap⟩, rfl⟩⟩
    have hnat : Sgap.card ≤ ∑ p₁ ∈ X, (X.filter fun p₂ => distT (angOf p₂) (angOf p₁) ≤ g).card := by
      calc Sgap.card ≤ (X.biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ p₁ ∈ X, ((X.filter fun p₂ => distT (angOf p₂) (angOf p₁) ≤ g).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ p₁ ∈ X, (X.filter fun p₂ => distT (angOf p₂) (angOf p₁) ≤ g).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
    calc (Sgap.card : ℝ)
        ≤ ∑ p₁ ∈ X, ((X.filter fun p₂ => distT (angOf p₂) (angOf p₁) ≤ g).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ _p₁ ∈ X, ((X.card : ℝ) * (2 * g + 4 * h) + 1) :=
          Finset.sum_le_sum fun p₁ _ => card_in_arc_of_near_polygon (by linarith) φ hdist (angOf p₁) hg0
      _ = (X.card : ℝ) * ((X.card : ℝ) * (2 * g + 4 * h) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hQ_final : (Q_ge3 X θ).card ≤ 3 * smallGapPairs.card := by
    calc (Q_ge3 X θ).card
        ≤ ∑ f ∈ ℱ, f.matchesCount X * (f.matchesCount X - 1) := hQ_le
      _ ≤ ∑ f ∈ ℱ, 3 * ((X.filter fun p => f.apply p ∈ X).offDiag.filter fun s => angleBetween s.1 s.2 ≤ g).card :=
          Finset.sum_le_sum hsmall_count
      _ = 3 * ∑ f ∈ ℱ, ((X.filter fun p => f.apply p ∈ X).offDiag.filter fun s => angleBetween s.1 s.2 ≤ g).card := by
          rw [← Finset.mul_sum]
      _ ≤ 3 * smallGapPairs.card := Nat.mul_le_mul_left 3 hsum_le
  calc ((Q_ge3 X θ).card : ℝ)
      ≤ 3 * (smallGapPairs.card : ℝ) := by exact_mod_cast hQ_final
    _ ≤ 3 * (2 * (X.card : ℝ) * (Sgap.card : ℝ)) := by
        have : (smallGapPairs.card : ℝ) ≤ 2 * (X.card : ℝ) * (Sgap.card : ℝ) := by exact_mod_cast hsmall_le
        linarith
    _ ≤ 3 * (2 * (X.card : ℝ) * ((X.card : ℝ) * ((X.card : ℝ) * (2 * g + 4 * h) + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left hSgap_le (by positivity)
    _ = 6 * (X.card : ℝ) ^ 2 * ((X.card : ℝ) * (2 * g + 4 * h) + 1) := by ring

end Erdos655
