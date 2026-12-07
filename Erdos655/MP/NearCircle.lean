module

public import Erdos655.MP.Mult
public import Erdos655.MP.Rich

@[expose] public section

/-!
# MP-lite L9: near-circle sets have few rich translations

`X` is within `h ≤ 1/5` of the unit polygon `V_n` and `Y = X ∪ R X`.

* (i) Arc confinement: the matches of `translation v` (`v ≠ 0`) lie in two arcs of radius
  `π √(δ / 2)`, `δ = 3h / |v| + 3h`; so a `λ`-rich translation has `|v| ≤ ρ = 3072 π² h / λ²`.
* (ii) Pair count: each `p ∈ Y` has at most `2 (n (4ρ + 4h) + 1)` partners `q ∈ Y` with
  `|q - p| ≤ ρ`.
* L9 `card_rich_translations_le`: `|T| ≤ 2 (n (4ρ + 12h) + 1) / λ`.
-/

open Finset EuclideanGeometry

namespace Erdos655.MP

open Classical

lemma angOf_reflectX (x : ℝ²) : angOf (IndirectIsom.reflectX.apply x) = -angOf x := by
  unfold angOf
  have : e2c (IndirectIsom.reflectX.apply x) = (starRingEnd ℂ) (e2c x) := by
    simp [IndirectIsom.reflectX, IndirectIsom.apply]
  rw [this, Complex.arg_conj_coe_angle]

lemma norm_reflectX (x : ℝ²) : ‖IndirectIsom.reflectX.apply x‖ = ‖x‖ := by
  simp [IndirectIsom.reflectX, IndirectIsom.apply, norm_c2e, norm_e2c]

lemma distT_neg_neg (α β : Real.Angle) : distT (-α) (-β) = distT α β := by
  unfold distT
  rw [show -α - -β = -(α - β) by abel, Real.Angle.abs_toReal_neg]

/-- Points of `Y = X ∪ R X` lie in the annulus `1 - h ≤ ‖y‖ ≤ 1 + h`. -/
lemma norm_near_of_mem_symY {X : Finset ℝ²} {h : ℝ} (hh : h ≤ 1 / 2) (φ : X ≃ Fin X.card)
    (hdist : ∀ x : X, dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ h) {y : ℝ²}
    (hy : y ∈ symY X) : 1 - h ≤ ‖y‖ ∧ ‖y‖ ≤ 1 + h := by
  have hX : ∀ x ∈ X, 1 - h ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + h := by
    intro x hx
    have hnv : ‖unitPolygonVert X.card (φ ⟨x, hx⟩)‖ = 1 := by
      unfold unitPolygonVert regPolygonVerts
      simp only [zero_add, one_smul, norm_c2e]
      exact Complex.norm_exp_ofReal_mul_I _
    have hna := norm_and_ang_of_near_unit hnv (hdist ⟨x, hx⟩) hh
    exact ⟨hna.1, hna.2.1⟩
  rcases mem_symY.mp hy with h1 | h1
  · exact hX y h1
  · have := hX _ h1
    rwa [norm_reflectX] at this

/-- Arc count for `Y = X ∪ R X`: twice the count for `X`. -/
lemma card_symY_in_arc {X : Finset ℝ²} {h : ℝ} (hh : h ≤ 1 / 2) (φ : X ≃ Fin X.card)
    (hdist : ∀ x : X, dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ h)
    (α : Real.Angle) {r : ℝ} (hr : 0 ≤ r) :
    (((symY X).filter fun y => distT (angOf y) α ≤ r).card : ℝ) ≤
      2 * ((X.card : ℝ) * (2 * r + 4 * h) + 1) := by
  have hsub : (symY X).filter (fun y => distT (angOf y) α ≤ r) ⊆
      (X.filter fun x => distT (angOf x) α ≤ r) ∪
        ((X.filter fun x => distT (angOf x) (-α) ≤ r).image IndirectIsom.reflectX.apply) := by
    intro y hy
    obtain ⟨hyY, hyα⟩ := Finset.mem_filter.mp hy
    rcases mem_symY.mp hyY with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hyα⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨h1, ?_⟩,
        IndirectIsom.reflectX_apply_self y⟩)
      rw [angOf_reflectX, distT_neg_neg]
      exact hyα
  have h1 := card_in_arc_of_near_polygon hh φ hdist α hr
  have h2 := card_in_arc_of_near_polygon hh φ hdist (-α) hr
  have h3 : ((symY X).filter (fun y => distT (angOf y) α ≤ r)).card ≤
      (X.filter fun x => distT (angOf x) α ≤ r).card +
        (X.filter fun x => distT (angOf x) (-α) ≤ r).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _))
  have h3R : (((symY X).filter (fun y => distT (angOf y) α ≤ r)).card : ℝ) ≤
      ((X.filter fun x => distT (angOf x) α ≤ r).card : ℝ) +
        ((X.filter fun x => distT (angOf x) (-α) ≤ r).card : ℝ) := by
    exact_mod_cast h3
  linarith

/-- Angle gap is at most twice the distance for points of norm `≥ 4/5`. -/
lemma distT_le_two_mul_dist {p q : ℝ²} (hp : 4 / 5 ≤ ‖p‖) (hq : 4 / 5 ≤ ‖q‖) :
    distT (angOf q) (angOf p) ≤ 2 * dist q p := by
  show angleBetween q p ≤ 2 * dist q p
  have hlaw := dist_sq_eq_law_of_cosines q p
  have hθ0 : 0 ≤ angleBetween q p := angleBetween_nonneg q p
  have hθπ : angleBetween q p ≤ Real.pi := angleBetween_le_pi q p
  have hcos := cos_sub_cos_ge_sq (le_refl 0) hθ0 hθπ
  rw [Real.cos_zero, sub_zero] at hcos
  have hpi := Real.pi_pos
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  have hcosle : Real.cos (angleBetween q p) ≤ 1 := Real.cos_le_one _
  have h1 : 2 * ‖q‖ * ‖p‖ * (1 - Real.cos (angleBetween q p)) ≤ dist q p ^ 2 := by
    nlinarith [sq_nonneg (‖q‖ - ‖p‖)]
  have h2 : 32 / 25 ≤ 2 * ‖q‖ * ‖p‖ := by nlinarith
  have h3a : 32 / 25 * (1 - Real.cos (angleBetween q p)) ≤
      2 * ‖q‖ * ‖p‖ * (1 - Real.cos (angleBetween q p)) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  have hu0 : 0 ≤ angleBetween q p ^ 2 / Real.pi ^ 2 := by positivity
  have hu : angleBetween q p ^ 2 = angleBetween q p ^ 2 / Real.pi ^ 2 * Real.pi ^ 2 := by
    field_simp
  have hπ2 : Real.pi ^ 2 ≤ 9.9225 := by nlinarith
  have h4 : angleBetween q p ^ 2 ≤ 4 * dist q p ^ 2 := by
    have e : 2 * angleBetween q p ^ 2 / Real.pi ^ 2 = 2 * (angleBetween q p ^ 2 / Real.pi ^ 2) := by
      ring
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hπ2)]
  have hd : 0 ≤ dist q p := dist_nonneg
  nlinarith [sq_nonneg (angleBetween q p - 2 * dist q p)]

/-- Real arithmetic behind the arc confinement. -/
lemma cos_dev_le {a b s C h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 5) (ha1 : 1 - h ≤ a)
    (ha2 : a ≤ 1 + h) (hb1 : 1 - h ≤ b) (hb2 : b ≤ 1 + h) (hs : 0 < s) (hsab : s ≤ a + b)
    (hlaw : b ^ 2 = a ^ 2 + s ^ 2 - 2 * a * s * C) :
    |C - s / 2| ≤ 3 * h / s + 3 * h := by
  have ha : 0 < a := by linarith
  have hC : C = (a ^ 2 + s ^ 2 - b ^ 2) / (2 * a * s) := by
    rw [eq_div_iff (by positivity)]; linarith
  have hsplit : C - s / 2 = (a ^ 2 - b ^ 2) / (2 * a * s) + s * (1 - a) / (2 * a) := by
    rw [hC, div_add_div _ _ (by positivity) (by positivity),
      div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hab : |a ^ 2 - b ^ 2| ≤ 4 * h := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb2) (by linarith : (0 : ℝ) ≤ 1 + h + b),
        mul_nonneg (sub_nonneg.mpr ha1) (by linarith : (0 : ℝ) ≤ a + 1 - h)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (by linarith : (0 : ℝ) ≤ 1 + h + a),
        mul_nonneg (sub_nonneg.mpr hb1) (by linarith : (0 : ℝ) ≤ b + 1 - h)]
  have h1 : |(a ^ 2 - b ^ 2) / (2 * a * s)| ≤ 3 * h / s := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * a * s),
      div_le_div_iff₀ (by positivity) hs]
    nlinarith [mul_le_mul_of_nonneg_right hab hs.le,
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * a - 4) hh0) hs.le]
  have h2 : |s * (1 - a) / (2 * a)| ≤ 3 * h := by
    rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos (by positivity : (0 : ℝ) < 2 * a),
      div_le_iff₀ (by positivity)]
    have h1a : |1 - a| ≤ h := by rw [abs_le]; constructor <;> linarith
    have hs24 : s ≤ 12 / 5 := by linarith
    nlinarith [mul_le_mul hs24 h1a (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 12 / 5),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * a - 12 / 5) hh0]
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- (i) Arc confinement: the matches of `translation v` in `Y` lie in two arcs of radius
`π √(δ / 2)`, `δ = 3h / ‖v‖ + 3h`. -/
lemma matches_translation_in_arcs {X : Finset ℝ²} {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 5)
    (φ : X ≃ Fin X.card) (hdist : ∀ x : X, dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ h)
    {v : ℂ} (hv : v ≠ 0) :
    ∃ α₁ α₂ : Real.Angle, ∀ p ∈ matchSet (translation v) (symY X),
      distT (angOf p) α₁ ≤ Real.pi * Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2) ∨
      distT (angOf p) α₂ ≤ Real.pi * Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2) := by
  set z : ℝ² := c2e (-v) with hzdef
  have hz : ‖z‖ = ‖v‖ := by rw [hzdef, norm_c2e, norm_neg]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set c₀ : ℝ := min 1 (‖v‖ / 2) with hc₀
  have hc₀0 : 0 ≤ c₀ := le_min zero_le_one (by positivity)
  have hc₀1 : c₀ ≤ 1 := min_le_left _ _
  set ψ₀ := Real.arccos c₀ with hψ₀
  have hψ₀0 : 0 ≤ ψ₀ := Real.arccos_nonneg _
  have hψ₀π : ψ₀ ≤ Real.pi := Real.arccos_le_pi _
  have hcosψ₀ : Real.cos ψ₀ = c₀ := Real.cos_arccos (by linarith) hc₀1
  refine ⟨angOf z + (ψ₀ : Real.Angle), angOf z - (ψ₀ : Real.Angle), ?_⟩
  intro p hp
  obtain ⟨hpY, hvY⟩ := mem_matchSet.mp hp
  have hA := norm_near_of_mem_symY (by linarith) φ hdist hpY
  have hB := norm_near_of_mem_symY (by linarith) φ hdist hvY
  have hnorm : ‖(translation v).apply p‖ = ‖p - z‖ := by
    rw [translation_apply, norm_c2e, ← norm_e2c (p - z), e2c_sub, hzdef, e2c_c2e, sub_neg_eq_add]
  rw [hnorm] at hB
  have hlaw := dist_sq_eq_law_of_cosines p z
  rw [dist_eq_norm] at hlaw
  have hsab : ‖z‖ ≤ ‖p‖ + ‖p - z‖ := by
    have := norm_sub_le p (p - z)
    rwa [sub_sub_cancel] at this
  have hdev := cos_dev_le hh0 hh hA.1 hA.2 hB.1 hB.2 (by rw [hz]; exact hvpos) hsab hlaw
  rw [hz] at hdev
  have hdev' : |Real.cos (angleBetween p z) - c₀| ≤ 3 * h / ‖v‖ + 3 * h := by
    rcases le_total (‖v‖ / 2) 1 with hle | hle
    · rw [hc₀, min_eq_right hle]; exact hdev
    · rw [hc₀, min_eq_left hle]
      have hc1 := Real.cos_le_one (angleBetween p z)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have h2 := neg_le_abs (Real.cos (angleBetween p z) - ‖v‖ / 2)
      linarith
  have hψ : |angleBetween p z - ψ₀| ≤ Real.pi * Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2) := by
    have h1 := abs_sub_le_pi_sqrt_cos (angleBetween_nonneg p z) (angleBetween_le_pi p z) hψ₀0 hψ₀π
    rw [hcosψ₀] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) Real.pi_pos.le)
    linarith
  have hdiff : angOf p - angOf z = (((angOf p - angOf z).toReal : ℝ) : Real.Angle) :=
    (Real.Angle.coe_toReal _).symm
  have hψeq : angleBetween p z = |(angOf p - angOf z).toReal| := rfl
  rw [hψeq] at hψ
  rcases le_or_gt 0 (angOf p - angOf z).toReal with ht | ht
  · left
    have e : angOf p - (angOf z + (ψ₀ : Real.Angle)) =
        (((angOf p - angOf z).toReal - ψ₀ : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_sub, ← hdiff]; abel
    unfold distT
    rw [e]
    refine (abs_toReal_coe_le_abs _).trans ?_
    rw [abs_of_nonneg ht] at hψ
    exact hψ
  · right
    have e : angOf p - (angOf z - (ψ₀ : Real.Angle)) =
        (((angOf p - angOf z).toReal + ψ₀ : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, ← hdiff]; abel
    unfold distT
    rw [e]
    refine (abs_toReal_coe_le_abs _).trans ?_
    rw [abs_of_neg ht] at hψ
    rw [show (angOf p - angOf z).toReal + ψ₀ = -(-(angOf p - angOf z).toReal - ψ₀) by ring,
      abs_neg]
    exact hψ

/-- (i) Match count of a non-zero translation on `Y`. -/
lemma matchesCount_translation_le {X : Finset ℝ²} {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 5)
    (φ : X ≃ Fin X.card) (hdist : ∀ x : X, dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ h)
    {v : ℂ} (hv : v ≠ 0) :
    ((translation v).matchesCount (symY X) : ℝ) ≤
      4 * ((X.card : ℝ) * (2 * (Real.pi * Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2)) + 4 * h) + 1) := by
  obtain ⟨α₁, α₂, harc⟩ := matches_translation_in_arcs hh0 hh φ hdist hv
  have hr : 0 ≤ Real.pi * Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2) := by positivity
  rw [← card_matchSet]
  have hsub : matchSet (translation v) (symY X) ⊆
      ((symY X).filter fun y =>
          distT (angOf y) α₁ ≤ Real.pi * Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2)) ∪
        ((symY X).filter fun y =>
          distT (angOf y) α₂ ≤ Real.pi * Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2)) := by
    intro p hp
    have hpY := (mem_matchSet.mp hp).1
    rcases harc p hp with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpY, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpY, h1⟩)
  have h1 := card_symY_in_arc (by linarith) φ hdist α₁ hr
  have h2 := card_symY_in_arc (by linarith) φ hdist α₂ hr
  have h3 : ((matchSet (translation v) (symY X)).card : ℝ) ≤
      (((symY X).filter fun y =>
          distT (angOf y) α₁ ≤ Real.pi * Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2)).card : ℝ) +
        (((symY X).filter fun y =>
          distT (angOf y) α₂ ≤ Real.pi * Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

/-- L9: near-circle sets have few rich translations. With `ρ = 3072 π² h / λ²`,
`|T| ≤ 2 (n (4ρ + 12h) + 1) / λ`. -/
theorem card_rich_translations_le {X : Finset ℝ²} {h : ℝ} (φ : X ≃ Fin X.card)
    (hdist : ∀ x : X, dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ h) (hh : h ≤ 1 / 5)
    (hX : 0 < X.card) {lam : ℝ} (hlam : 0 < lam) (hsmall : 64 * h + 8 / X.card ≤ lam)
    (hsmall' : 3072 * Real.pi ^ 2 * h ≤ lam ^ 2) (T : Finset ℂ)
    (hT : ∀ v ∈ T, v ≠ 0 ∧ lam * (symY X).card ≤ (translation v).matchesCount (symY X)) :
    (T.card : ℝ) ≤
      2 * (X.card * (4 * (3072 * Real.pi ^ 2 * h / lam ^ 2) + 12 * h) + 1) / lam := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hX
  have hh0 : 0 ≤ h := dist_nonneg.trans (hdist ⟨x₀, hx₀⟩)
  have hnR : (0 : ℝ) < X.card := by exact_mod_cast hX
  have hNn : (X.card : ℝ) ≤ (symY X).card := by exact_mod_cast card_le_card_symY X
  have hpi := Real.pi_pos
  have hn8 : 8 ≤ lam * X.card := by
    have : 8 / (X.card : ℝ) ≤ lam := by linarith
    rwa [div_le_iff₀ hnR] at this
  have h16 : 16 * X.card * h + 2 ≤ lam * X.card / 4 := by
    have := mul_le_mul_of_nonneg_right hsmall (by positivity : (0 : ℝ) ≤ X.card / 4)
    have e : (64 * h + 8 / X.card) * (X.card / 4) = 16 * X.card * h + 2 := by
      field_simp; ring
    linarith
  set ρ := 3072 * Real.pi ^ 2 * h / lam ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  -- (i) every rich `v` has `‖v‖ ≤ ρ`
  have hsmallv : ∀ v ∈ T, ‖v‖ ≤ ρ := by
    intro v hvT
    obtain ⟨hv0, hvrich⟩ := hT v hvT
    by_contra hgt
    push Not at hgt
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hm := matchesCount_translation_le hh0 hh φ hdist hv0
    have hlt : 3072 * Real.pi ^ 2 * h < ‖v‖ * lam ^ 2 := by
      rw [hρ, div_lt_iff₀ (by positivity)] at hgt; linarith
    have hδ1 : 3 * h / ‖v‖ ≤ lam ^ 2 / (1024 * Real.pi ^ 2) := by
      rw [div_le_div_iff₀ hvpos (by positivity)]; nlinarith
    have hδ2 : 3 * h ≤ lam ^ 2 / (1024 * Real.pi ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hsq : Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2) ≤ lam / (32 * Real.pi) := by
      rw [Real.sqrt_le_left (by positivity)]
      have e : (lam / (32 * Real.pi)) ^ 2 = lam ^ 2 / (1024 * Real.pi ^ 2) := by
        rw [div_pow, mul_pow]; norm_num
      rw [e]; linarith
    have hsq' : Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2) * (32 * Real.pi) ≤ lam :=
      (le_div_iff₀ (by positivity)).mp hsq
    have hr : Real.pi * Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2) ≤ lam / 32 := by linarith
    have hnr : (X.card : ℝ) * (2 * (Real.pi * Real.sqrt ((3 * h / ‖v‖ + 3 * h) / 2))) ≤
        X.card * (lam / 16) := by
      apply mul_le_mul_of_nonneg_left _ hnR.le; linarith
    have hNl : lam * (X.card : ℝ) ≤ lam * (symY X).card := mul_le_mul_of_nonneg_left hNn hlam.le
    linarith
  -- (ii) double count over pairs `(p, p + v)`
  let D := T.sigma fun v => matchSet (translation v) (symY X)
  have hDlow : (T.card : ℝ) * (lam * (symY X).card) ≤ D.card := by
    have hcard : (D.card : ℝ) = ∑ v ∈ T, ((matchSet (translation v) (symY X)).card : ℝ) := by
      rw [Finset.card_sigma]; push_cast; rfl
    rw [hcard]
    have : ∑ _v ∈ T, lam * ((symY X).card : ℝ) ≤
        ∑ v ∈ T, ((matchSet (translation v) (symY X)).card : ℝ) :=
      Finset.sum_le_sum fun v hv => by rw [card_matchSet]; exact (hT v hv).2
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hfib : ∀ p ∈ symY X, (((D.filter fun x => x.2 = p).card : ℕ) : ℝ) ≤
      2 * ((X.card : ℝ) * (2 * (2 * ρ) + 4 * h) + 1) := by
    intro p hp
    have hpn := norm_near_of_mem_symY (by linarith) φ hdist hp
    have hle : (D.filter fun x => x.2 = p).card ≤
        ((symY X).filter fun q => distT (angOf q) (angOf p) ≤ 2 * ρ).card := by
      refine Finset.card_le_card_of_injOn (fun x => (translation x.1).apply p) ?_ ?_
      · intro x hx
        obtain ⟨hxD, hxp⟩ := Finset.mem_filter.mp hx
        obtain ⟨hvT, hpm⟩ := Finset.mem_sigma.mp hxD
        rw [hxp] at hpm
        have hqY := (mem_matchSet.mp hpm).2
        have hqn := norm_near_of_mem_symY (by linarith) φ hdist hqY
        refine Finset.mem_filter.mpr ⟨hqY, ?_⟩
        have hd : dist ((translation x.1).apply p) p = ‖x.1‖ := by
          rw [← dist_e2c, translation_apply, e2c_c2e, dist_eq_norm, add_sub_cancel_left]
        calc distT (angOf ((translation x.1).apply p)) (angOf p)
            ≤ 2 * dist ((translation x.1).apply p) p :=
              distT_le_two_mul_dist (by linarith [hpn.1]) (by linarith [hqn.1])
          _ ≤ 2 * ρ := by rw [hd]; linarith [hsmallv x.1 hvT]
      · intro x hx y hy hxy
        have hxp := (Finset.mem_filter.mp hx).2
        have hyp := (Finset.mem_filter.mp hy).2
        have h1 : x.1 = y.1 := by
          have h1 := congrArg e2c hxy
          simp only [translation_apply, e2c_c2e] at h1
          exact add_left_cancel h1
        exact Sigma.ext h1 (heq_of_eq (hxp.trans hyp.symm))
    have harc := card_symY_in_arc (by linarith) φ hdist (angOf p) (by positivity : (0 : ℝ) ≤ 2 * ρ)
    have hleR : (((D.filter fun x => x.2 = p).card : ℕ) : ℝ) ≤
        (((symY X).filter fun q => distT (angOf q) (angOf p) ≤ 2 * ρ).card : ℝ) := by
      exact_mod_cast hle
    linarith
  have hDup : (D.card : ℝ) ≤ (symY X).card * (2 * ((X.card : ℝ) * (2 * (2 * ρ) + 4 * h) + 1)) := by
    have hcard : D.card = ∑ p ∈ symY X, (D.filter fun x => x.2 = p).card :=
      Finset.card_eq_sum_card_fiberwise
        (fun x hx => matchSet_subset _ _ (Finset.mem_sigma.mp hx).2)
    have e : (D.card : ℝ) = ∑ p ∈ symY X, ((D.filter fun x => x.2 = p).card : ℝ) := by
      rw [hcard]; push_cast; rfl
    rw [e]
    have h2 := Finset.sum_le_sum hfib
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    exact h2
  have hYpos : (0 : ℝ) < (symY X).card := lt_of_lt_of_le hnR hNn
  rw [le_div_iff₀ hlam]
  have key : (T.card : ℝ) * lam * (symY X).card ≤
      2 * ((X.card : ℝ) * (4 * ρ + 4 * h) + 1) * (symY X).card := by
    nlinarith
  have key2 : (T.card : ℝ) * lam ≤ 2 * ((X.card : ℝ) * (4 * ρ + 4 * h) + 1) :=
    le_of_mul_le_mul_right key hYpos
  have : (X.card : ℝ) * (4 * ρ + 4 * h) ≤ X.card * (4 * ρ + 12 * h) :=
    mul_le_mul_of_nonneg_left (by linarith) hnR.le
  linarith

end Erdos655.MP
