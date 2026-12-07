module

public import Erdos655.Energy
public import Erdos655.MP.Assembly
public import Erdos655.PTS.Cor
public import Erdos655.PdZ.Thm
public import Erdos655.CPS.Thm
public import Erdos655.CPS.Final

@[expose] public section

/-!
# Erdős #655 from Rudnev's point–plane bound over `ℂ`

`erdos_655_general_position_of_hypsq'` is `erdos_655_general_position_of_hypsq` (Energy.lean) with
`HypMP` replaced by `MP.HypRudnevC`: the rich-plane bound comes from `MP.lem_richplanes'`
(MP-lite L10), and `η₀` gets one more `min` (`2 h₀`). Then Pham–Tran–Shen (`thm_PTSq`),
Pach–de Zeeuw on conics (`thm_PdZ2w`) and Cardinal–Payne–Solomon (`CPS.hypCPS`) are proved, so
`erdos_655_general_position_of_rudnev` rests on `MP.HypRudnevC` alone.
-/

open Filter Finset EuclideanGeometry

namespace Erdos655

set_option maxHeartbeats 1600000 in
/-- Main theorem of Erdős #655 (general-position variant) from `HypPTSq`, `HypPdZ2w`,
`MP.HypRudnevC` and `HypCPS`: `erdos_655_general_position_of_hypsq` with `MP.lem_richplanes'`
in place of `lem_richplanes`. -/
theorem erdos_655_general_position_of_hypsq'
    (hPTSq : HypPTSq) (hPdZ : HypPdZ2w) (hR : MP.HypRudnevC) (hCPS : HypCPS) :
    erdos_655_general_position_stmt := by
  classical
  obtain ⟨c₂, hc₂, hconic⟩ := lem_conic hPdZ
  obtain ⟨C₁, hC₁, hcps⟩ := hCPS
  -- Fixed small parameters ε and σ
  let ε : ℝ := 1 / 64
  have hε : 0 < ε := by norm_num
  let σ : ℝ := min 1 (1 / (128 * C₁))
  have hσ : 0 < σ := lt_min zero_lt_one (by positivity)
  have hσ_C₁ : 16 * C₁ * σ ≤ 1 / 8 := by
    have hle : σ ≤ 1 / (128 * C₁) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 16 * C₁)
    have hcancel : 16 * C₁ * (1 / (128 * C₁)) = 1 / 8 := by field_simp [ne_of_gt hC₁]; ring
    linarith
  obtain ⟨h₀, hh₀, N₁, hrich⟩ := MP.lem_richplanes' hR hσ hε
  -- Coefficient A for the O(η^(1/3)) error term:
  -- We bound every small term in E / n³ (except 8ε + 16 C₁ σ ≤ 1/4) by A * η^(1/3)!
  -- Specifically, when η ≤ 1 and θ = η^(1/3) and h ≤ η and 1/n ≤ η:
  --   badPairs / n³ ≤ 4 * (2 θ + 4 h + 1/n) ≤ 4 * (2 + 4 + 1) * η^(1/3) = 28 η^(1/3)
  --   2 * Q_ge3 / n³ ≤ 12 * (2 π √(35 η^(2/3)) + 4 η + η) ≤ 12 * (8 * 6 + 5) * η^(1/3) = 636 η^(1/3)
  --   2 * Q_tr / n³ ≤ 4 / n ≤ 4 η^(1/3)
  --   2 * Q_rot_surv_err / n³ ≤ 16 * C₁ * 15 * √(η^(2/3) + η + η) ≤ 240 * C₁ * 2 * η^(1/3) = 480 * C₁ * η^(1/3)
  -- Total coefficient A = 668 + 480 * C₁!
  let A : ℝ := 668 + 480 * C₁
  have hA_pos : 0 < A := by positivity
  -- Choose η₀ > 0 small enough so:
  --   η₀ ≤ 1/1000000 (gives h ≤ 1/4, θ ≤ 1/8, 6π√h ≤ θ since 6π η₀^(1/6) ≤ 24 * (1/10) ... wait:
  --   (6π)^6 < 20^6 = 64,000,000, so η₀ ≤ 1 / 10^9 gives 6π η₀^(1/6) ≤ 6π / 10^(3/2) < 19 / 31 < 1!)
  --   AND A * η₀^(1/3) ≤ 1/4!
  --   AND η₀ ≤ 2 h₀, so that h = η₀ / 2 ≤ h₀ (`MP.lem_richplanes'`).
  let η₀ : ℝ := min (min (1 / (10 ^ 9 : ℝ)) ((1 / (4 * A)) ^ 3)) (2 * h₀)
  have hη₀_pos : 0 < η₀ := lt_min (lt_min (by norm_num) (by positivity)) (mul_pos two_pos hh₀)
  have hη₀_small : η₀ ≤ 1 / (10 ^ 9 : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀_A : η₀ ≤ (1 / (4 * A)) ^ 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀_h₀ : η₀ ≤ 2 * h₀ := min_le_right _ _
  -- Qualitative polygon structure with target displacement `2 * (η₀ / 4)`
  obtain ⟨ηP, hηP, N₂, hpoly⟩ := lem_polyq hPTSq (δ := η₀ / 4) (by positivity)
  -- Choose c > 0
  let c : ℝ := min (1 / 2) (ηP / 2)
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_ηP : c ≤ ηP / 2 := min_le_right _ _
  -- Choose N sufficiently large
  obtain ⟨N, hN_ge⟩ : ∃ N : ℕ,
      N₁ ≤ N ∧ 10 ≤ N ∧ N₂ ≤ N ∧ 2 / ηP ≤ (N : ℝ) ∧ 4 / η₀ ≤ (N : ℝ) ∧
      16 ≤ σ * (N : ℝ) ∧
      (4 / (σ * c₂ ^ ((5 : ℝ) / 6))) ^ 6 ≤ (N : ℝ) := by
    let B : ℝ := max (max (max (N₁ : ℝ) 10) (max (N₂ : ℝ) (2 / ηP)))
      (max (max (4 / η₀) (16 / σ)) ((4 / (σ * c₂ ^ ((5 : ℝ) / 6))) ^ 6))
    obtain ⟨N, hN⟩ := exists_nat_gt B
    have hB1 : (N₁ : ℝ) ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have hB2 : (10 : ℝ) ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have hB3 : (N₂ : ℝ) ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have hB4 : 2 / ηP ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    have hB5 : 4 / η₀ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
    have hB6 : 16 / σ ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
    have hB7 : (4 / (σ * c₂ ^ ((5 : ℝ) / 6))) ^ 6 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨N, by exact_mod_cast (lt_of_le_of_lt hB1 hN).le, by exact_mod_cast (lt_of_le_of_lt hB2 hN).le,
      by exact_mod_cast (lt_of_le_of_lt hB3 hN).le, (lt_of_le_of_lt hB4 hN).le,
      (lt_of_le_of_lt hB5 hN).le, ?_, (lt_of_le_of_lt hB7 hN).le⟩
    have := (div_lt_iff₀ hσ).mp (lt_of_le_of_lt hB6 hN)
    linarith only [this]
  refine ⟨c, hc_pos, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn X hcard hV hG => ?_⟩
  by_contra hlt
  push Not at hlt
  have hn10 : 10 ≤ n := le_trans hN_ge.2.1 hn
  have hn3 : 3 ≤ X.card := by omega
  have hn1 : 1 ≤ X.card := by omega
  have hn_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast (by omega : 0 < X.card)
  have hN_le_n : (N : ℝ) ≤ (X.card : ℝ) := by rw [hcard]; exact_mod_cast hn
  -- Since (distinctDistances X : ℝ) < (1 + c) * n / 2 and c ≤ 1/2, we have D ≤ n
  have hD_lt : 2 * (distinctDistances X : ℝ) < (1 + c) * (X.card : ℝ) := by
    rw [hcard]; linarith
  have hD_le_n : distinctDistances X ≤ X.card := by
    have : (distinctDistances X : ℝ) < (X.card : ℝ) := by nlinarith
    exact le_of_lt (by exact_mod_cast this)
  -- The disk-count discrepancy k = 2D - n + 1 is at most ηP * n
  have hk_le : 2 * (distinctDistances X : ℝ) - (X.card : ℝ) + 1 ≤ ηP * (X.card : ℝ) := by
    have h2η : 2 / ηP ≤ (X.card : ℝ) := le_trans hN_ge.2.2.2.1 hN_le_n
    have h1 : 1 ≤ ηP / 2 * (X.card : ℝ) := by
      rw [div_le_iff₀ hηP] at h2η; linarith only [h2η]
    have hcn : c * (X.card : ℝ) ≤ ηP / 2 * (X.card : ℝ) := mul_le_mul_of_nonneg_right hc_ηP hn_pos.le
    linarith only [hD_lt, h1, hcn]
  have hN2 : N₂ ≤ X.card := by rw [hcard]; exact le_trans hN_ge.2.2.1 hn
  -- Apply lem_polyq to get normalized X' = X.image s.apply with diam = 2, near V_n within h
  obtain ⟨s, φ₀, hdiam', _, hdist'⟩ := hpoly hV hn3 hN2 hk_le
  let X' : Finset ℝ² := X.image s.apply
  have hcard' : X'.card = X.card := s.image_card X
  have hV' : IsValid X' := s.isValid_image hV
  have hG' : InGeneralPosition (X' : Set ℝ²) := s.inGeneralPosition_image hG
  have hD' : distinctDistances X' = distinctDistances X := s.distinctDistances_image X
  have hE' : distEnergy X' = distEnergy X := s.distEnergy_image X
  have hn3' : 3 ≤ X'.card := by rw [hcard']; exact hn3
  have hn1' : 1 ≤ X'.card := by omega
  have hn_pos' : (0 : ℝ) < (X'.card : ℝ) := by rw [hcard']; exact hn_pos
  -- Transport φ₀ : X' ≃ Fin X.card to φ : X' ≃ Fin X'.card
  let φ : X' ≃ Fin X'.card := φ₀.trans (finCongr hcard'.symm)
  set h : ℝ := 2 * (η₀ / 4) with hh_def
  have hh0 : 0 ≤ h := by positivity
  have hh_le_h₀ : h ≤ h₀ := by rw [hh_def]; linarith only [hη₀_h₀]
  have hdist : ∀ x : X', dist (x : ℝ²) (unitPolygonVert X'.card (φ x)) ≤ h := by
    intro x
    have hx := hdist' x
    have hv_eq : unitPolygonVert X'.card (φ x) = unitPolygonVert X.card (φ₀ x) := by
      unfold unitPolygonVert regPolygonVerts φ
      simp [hcard']
    rw [hv_eq]; exact hx
  have hdiam_le2 : ∀ x ∈ X', ∀ y ∈ X', dist x y ≤ 2 := by
    intro x hx y hy
    rw [← hdiam']
    exact Metric.dist_le_diam_of_mem X'.finite_toSet.isBounded hx hy
  -- Bound η = h + 1 / n ≤ η₀
  set η : ℝ := h + 1 / (X'.card : ℝ)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ η₀ := by
    have h4 : 4 / η₀ ≤ (X.card : ℝ) := le_trans hN_ge.2.2.2.2.1 hN_le_n
    have h1n : 1 / (X.card : ℝ) ≤ η₀ / 4 := by
      rw [div_le_iff₀ hn_pos]; rw [div_le_iff₀ hη₀_pos] at h4; linarith only [h4]
    change h + 1 / (X'.card : ℝ) ≤ η₀
    rw [hcard']
    linarith only [hh_def, h1n, hη₀_pos]
  have hη_le1 : η ≤ 1 := le_trans hη_le (le_trans hη₀_small (by norm_num))
  set θ : ℝ := η ^ ((1 : ℝ) / 3)
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hη_pos _
  have hθ_cube : θ ^ 3 = η := by
    rw [← Real.rpow_natCast θ 3, ← Real.rpow_mul (le_of_lt hη_pos)]
    norm_num
  have hθ_le_1e3 : θ ≤ 1 / 1000 := by
    have h1 : η ≤ (1 / 1000 : ℝ) ^ 3 := by
      have : (1 / 1000 : ℝ) ^ 3 = 1 / (10 ^ 9 : ℝ) := by norm_num
      linarith only [this, le_trans hη_le hη₀_small]
    have h2 := Real.rpow_le_rpow (le_of_lt hη_pos) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (1 / 1000 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have hh_le_η : h ≤ η := by
    have hpos : (0 : ℝ) < 1 / (X'.card : ℝ) := div_pos zero_lt_one hn_pos'
    show h ≤ h + 1 / (X'.card : ℝ)
    linarith only [hpos]
  have hh_le_quarter : h ≤ 1 / 4 := le_trans hh_le_η (le_trans hη_le (le_trans hη₀_small (by norm_num)))
  have hθ_le_eighth : θ ≤ 1 / 8 := le_trans hθ_le_1e3 (by norm_num)
  -- Check 6π √h ≤ θ (since √h ≤ √η = θ^(3/2), so 6π √h / θ ≤ 6π √θ ≤ 24 / √1000 < 24/30 < 1!)
  have hsqrt_le : 6 * Real.pi * Real.sqrt h ≤ θ := by
    have hsq : (6 * Real.pi * Real.sqrt h) ^ 2 ≤ θ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hh0]
      have h1 : (6 * Real.pi) ^ 2 ≤ 600 := by
        nlinarith only [Real.pi_lt_four, Real.pi_pos]
      have h2 : (6 * Real.pi) ^ 2 * h ≤ 600 * η := by
        nlinarith only [h1, hh0, hh_le_η]
      have h3 : 600 * θ ^ 3 ≤ θ ^ 2 := by
        nlinarith only [hθ0, hθ_le_1e3, sq_nonneg θ]
      rw [hθ_cube] at h3
      linarith only [h2, h3]
    have hnn : 0 ≤ 6 * Real.pi * Real.sqrt h := by positivity
    nlinarith only [hsq, hθ0, hnn]
  -- Check h / θ ≤ θ² and 1 / n ≤ η = θ³ ≤ θ
  have hh_div_θ : h / θ ≤ θ ^ 2 := by
    rw [div_le_iff₀ hθ0]
    nlinarith only [hh_le_η, hθ_cube]
  have hτ2 : 10 * Real.pi * h / θ + 1 / (X'.card : ℝ) < 2 := by
    have hpi4 := Real.pi_lt_four
    have hrew : 10 * Real.pi * h / θ = 10 * Real.pi * (h / θ) := by ring
    have hθ2 : θ ^ 2 ≤ 1 / 1000 := by nlinarith only [hθ0, hθ_le_1e3]
    have h1n : 1 / (X'.card : ℝ) ≤ η := by
      show 1 / (X'.card : ℝ) ≤ h + 1 / (X'.card : ℝ); linarith only [hh0]
    have hterm : 10 * Real.pi * (h / θ) ≤ 40 * (1 / 1000) := by
      have hnn : 0 ≤ h / θ := div_nonneg hh0 (le_of_lt hθ0)
      nlinarith only [hpi4, Real.pi_pos, hh_div_θ, hθ2, hnn]
    linarith only [hrew, hterm, h1n, hη_le1]
  -- Check M₂ bound for X': 4 * max (maxOnConic X') 2 ≤ σ * n
  have hM2' : (4 * max (maxOnConic X') 2 : ℝ) ≤ σ * (X'.card : ℝ) := by
    have hcon := hconic X' hG' (by rw [hD', hcard']; exact hD_le_n)
    have h4 : (4 * 4 : ℝ) ≤ σ * (X'.card : ℝ) := by
      have h16 : (16 : ℝ) ≤ σ * (N : ℝ) := hN_ge.2.2.2.2.2.1
      rw [hcard']; nlinarith only [h16, hσ, hN_le_n]
    have h34 : 4 * (((X'.card : ℝ) / c₂) ^ ((5 : ℝ) / 6)) ≤ σ * (X'.card : ℝ) := by
      have hN4 : (4 / (σ * c₂ ^ ((5 : ℝ) / 6))) ^ 6 ≤ (X'.card : ℝ) := by
        rw [hcard']; exact le_trans hN_ge.2.2.2.2.2.2 hN_le_n
      have hpow14 := Real.rpow_le_rpow (by positivity) hN4 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast (4 / (σ * c₂ ^ ((5 : ℝ) / 6))) 6,
        ← Real.rpow_mul (by positivity)] at hpow14
      norm_num at hpow14
      have hmul : 4 ≤ σ * c₂ ^ ((5 : ℝ) / 6) * (X'.card : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [div_le_iff₀ (by positivity)] at hpow14; linarith only [hpow14]
      have hdiv_rpow : ((X'.card : ℝ) / c₂) ^ ((5 : ℝ) / 6) =
          (X'.card : ℝ) ^ ((5 : ℝ) / 6) / c₂ ^ ((5 : ℝ) / 6) :=
        Real.div_rpow (le_of_lt hn_pos') (le_of_lt hc₂) _
      rw [hdiv_rpow]
      have hsplit : (X'.card : ℝ) = (X'.card : ℝ) ^ ((5 : ℝ) / 6) * (X'.card : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_add hn_pos']; norm_num
      have hstep : 4 * (X'.card : ℝ) ^ ((5 : ℝ) / 6) ≤
          (σ * c₂ ^ ((5 : ℝ) / 6) * (X'.card : ℝ) ^ ((1 : ℝ) / 6)) * (X'.card : ℝ) ^ ((5 : ℝ) / 6) :=
        mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (le_of_lt hn_pos') _)
      have hc2_pos : 0 < c₂ ^ ((5 : ℝ) / 6) := Real.rpow_pos_of_pos hc₂ _
      calc 4 * ((X'.card : ℝ) ^ ((5 : ℝ) / 6) / c₂ ^ ((5 : ℝ) / 6))
          = (4 * (X'.card : ℝ) ^ ((5 : ℝ) / 6)) / c₂ ^ ((5 : ℝ) / 6) := by ring
        _ ≤ ((σ * c₂ ^ ((5 : ℝ) / 6) * (X'.card : ℝ) ^ ((1 : ℝ) / 6)) * (X'.card : ℝ) ^ ((5 : ℝ) / 6)) /
            c₂ ^ ((5 : ℝ) / 6) := div_le_div_of_nonneg_right hstep (le_of_lt hc2_pos)
        _ = σ * ((X'.card : ℝ) ^ ((5 : ℝ) / 6) * (X'.card : ℝ) ^ ((1 : ℝ) / 6)) := by
            rw [div_eq_iff (ne_of_gt hc2_pos)]; ring
        _ = σ * (X'.card : ℝ) := by rw [← hsplit]
    have hmax_le : (max (maxOnConic X') 2 : ℝ) ≤ max 4 (((X'.card : ℝ) / c₂) ^ ((5 : ℝ) / 6)) := by
      exact max_le hcon (le_trans (by norm_num : (2 : ℝ) ≤ 4) (le_max_left _ _))
    calc (4 * max (maxOnConic X') 2 : ℝ)
        ≤ 4 * max 4 (((X'.card : ℝ) / c₂) ^ ((5 : ℝ) / 6)) := by
          have hcm : ((max (maxOnConic X') 2 : ℕ) : ℝ) = max ((maxOnConic X' : ℕ) : ℝ) 2 := by
            rw [Nat.cast_max]; norm_num
          linarith only [hmax_le, hcm]
      _ = max (4 * 4) (4 * (((X'.card : ℝ) / c₂) ^ ((5 : ℝ) / 6))) := by
          rw [mul_max_of_nonneg _ _ (by norm_num)]
      _ ≤ σ * (X'.card : ℝ) := max_le h4 h34
  -- Assemble all four upper bounds on E(X')
  have hann : ∀ x ∈ X', 1 - h ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + h := by
    intro x hx
    have hnv : ‖unitPolygonVert X'.card (φ ⟨x, hx⟩)‖ = 1 := by
      unfold unitPolygonVert regPolygonVerts
      simp only [zero_add, one_smul, norm_c2e]
      exact Complex.norm_exp_ofReal_mul_I _
    have hna := norm_and_ang_of_near_unit hnv (hdist ⟨x, hx⟩) (by linarith only [hh_le_quarter])
    exact ⟨hna.1, hna.2.1⟩
  have hE_split := eq_Esplit hh0 hh_le_quarter hθ0 hθ_le_eighth hsqrt_le hann hdiam_le2
  have hQ_split := card_keptSelectedPairs_le_split X' θ
  have hbad := lem_bad hV' (by linarith only [hh_le_quarter] : h ≤ 1 / 2) (le_of_lt hθ0) φ hdist
  have hrich_Q := lem_rich hV' hh0 hh_le_quarter hθ0 hθ_le_eighth hsqrt_le φ hdist hdiam_le2
  have htr_Q := lem_Qtr X' θ
  have hrot_Q := lem_rot hC₁ hcps hV' hn1' hσ hε
    (hrich X' h φ hG' (by rw [hcard', hcard]; exact le_trans hN_ge.1 hn) hh0 hh_le_h₀ hdist)
    hM2' hh0 hh_le_quarter hθ0 hθ_le_eighth hsqrt_le hτ2 φ hdist hdiam_le2
  -- Combine into E(X') ≤ (1/2) * n³!
  have hθ_A : A * θ ≤ 1 / 4 := by
    have h1 : θ ≤ 1 / (4 * A) := by
      have h := Real.rpow_le_rpow (le_of_lt hη_pos) (le_trans hη_le hη₀_A) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hcube : ((1 / (4 * A)) ^ 3) ^ ((1 : ℝ) / 3) = 1 / (4 * A) := by
        rw [← Real.rpow_natCast (1 / (4 * A)) 3, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hcube] at h; exact h
    calc A * θ ≤ A * (1 / (4 * A)) := mul_le_mul_of_nonneg_left h1 hA_pos.le
      _ = 1 / 4 := by field_simp
  have hη_le_θ2 : η ≤ θ ^ 2 := by rw [← hθ_cube]; nlinarith only [hθ0, hθ_le_1e3, sq_nonneg θ]
  have hη_le_θ : η ≤ θ := by rw [← hθ_cube]; nlinarith only [hθ0, hθ_le_1e3, sq_nonneg θ]
  have h1n_le_θ : 1 / (X'.card : ℝ) ≤ θ := by
    have h1 : 1 / (X'.card : ℝ) ≤ η := by
      show 1 / (X'.card : ℝ) ≤ h + 1 / (X'.card : ℝ); linarith only [hh0]
    linarith only [h1, hη_le_θ]
  have hh_le_θ : h ≤ θ := le_trans hh_le_η hη_le_θ
  have hsqrt35 : Real.sqrt (35 * h / θ) ≤ 6 * θ := by
    have hsq : 35 * h / θ ≤ (6 * θ) ^ 2 := by
      have hrew : 35 * h / θ = 35 * (h / θ) := by ring
      nlinarith only [hrew, hh_div_θ, sq_nonneg θ]
    exact (Real.sqrt_le_left (by positivity)).mpr hsq
  have hsqrt_rot : Real.sqrt (h / θ + h + 1 / (X'.card : ℝ)) ≤ 2 * θ := by
    have hsq : h / θ + h + 1 / (X'.card : ℝ) ≤ (2 * θ) ^ 2 := by
      have hη_def : h + 1 / (X'.card : ℝ) = η := rfl
      nlinarith only [hh_div_θ, hη_le_θ2, hη_def, sq_nonneg θ]
    exact (Real.sqrt_le_left (by positivity)).mpr hsq
  have hn3_pos : 0 < (X'.card : ℝ) ^ 3 := by positivity
  have hn1c : 1 / (X'.card : ℝ) * (X'.card : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hn_pos')
  have hE_up : (distEnergy X' : ℝ) ≤ (1 / 2) * (X'.card : ℝ) ^ 3 := by
    have hbad_s : 4 * (X'.card : ℝ) ^ 2 * ((X'.card : ℝ) * (2 * θ + 4 * h) + 1) ≤
        28 * θ * (X'.card : ℝ) ^ 3 := by
      have hid : 4 * (X'.card : ℝ) ^ 2 * ((X'.card : ℝ) * (2 * θ + 4 * h) + 1) =
          4 * (2 * θ + 4 * h + 1 / (X'.card : ℝ)) * (X'.card : ℝ) ^ 3 := by
        linear_combination (-4 * (X'.card : ℝ) ^ 2) * hn1c
      rw [hid]
      have hcoeff : 4 * (2 * θ + 4 * h + 1 / (X'.card : ℝ)) ≤ 28 * θ := by
        linarith only [hh_le_θ, h1n_le_θ]
      exact mul_le_mul_of_nonneg_right hcoeff (le_of_lt hn3_pos)
    have hrich_s : 2 * (6 * (X'.card : ℝ) ^ 2 *
        ((X'.card : ℝ) * (2 * (Real.pi * Real.sqrt (35 * h / θ)) + 4 * h) + 1)) ≤
        636 * θ * (X'.card : ℝ) ^ 3 := by
      have hid : 2 * (6 * (X'.card : ℝ) ^ 2 *
          ((X'.card : ℝ) * (2 * (Real.pi * Real.sqrt (35 * h / θ)) + 4 * h) + 1)) =
          12 * (2 * Real.pi * Real.sqrt (35 * h / θ) + 4 * h + 1 / (X'.card : ℝ)) * (X'.card : ℝ) ^ 3 := by
        linear_combination (-12 * (X'.card : ℝ) ^ 2) * hn1c
      rw [hid]
      have hterm : 2 * Real.pi * Real.sqrt (35 * h / θ) ≤ 48 * θ := by
        nlinarith only [Real.pi_lt_four, Real.pi_pos, hsqrt35, Real.sqrt_nonneg (35 * h / θ), hθ0]
      have hcoeff : 12 * (2 * Real.pi * Real.sqrt (35 * h / θ) + 4 * h + 1 / (X'.card : ℝ)) ≤ 636 * θ := by
        linarith only [hterm, hh_le_θ, h1n_le_θ]
      exact mul_le_mul_of_nonneg_right hcoeff (le_of_lt hn3_pos)
    have htr_s : 2 * ((Q_tr X' θ).card : ℝ) ≤ 4 * θ * (X'.card : ℝ) ^ 3 := by
      have h1 : ((Q_tr X' θ).card : ℝ) ≤ 2 * (X'.card : ℝ) ^ 2 := by exact_mod_cast htr_Q
      have h2 : 4 * (X'.card : ℝ) ^ 2 = 4 * (1 / (X'.card : ℝ)) * (X'.card : ℝ) ^ 3 := by
        linear_combination (-4 * (X'.card : ℝ) ^ 2) * hn1c
      have h3 : 4 * (1 / (X'.card : ℝ)) * (X'.card : ℝ) ^ 3 ≤ 4 * θ * (X'.card : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith only [h1n_le_θ]) (le_of_lt hn3_pos)
      linarith only [h1, h2, h3]
    have hrot_s : 2 * ((Q_rot X' θ).card : ℝ) ≤
        (8 * ε + 16 * C₁ * σ + 480 * C₁ * θ) * (X'.card : ℝ) ^ 3 := by
      have h1 : 15 * Real.sqrt (h / θ + h + 1 / (X'.card : ℝ)) ≤ 30 * θ := by linarith only [hsqrt_rot]
      have h2 : 16 * C₁ * (15 * Real.sqrt (h / θ + h + 1 / (X'.card : ℝ)) + σ) ≤
          16 * C₁ * (30 * θ + σ) := mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
      have h3 : 2 * (4 * ε * (X'.card : ℝ) ^ 3 +
          8 * C₁ * (15 * Real.sqrt (h / θ + h + 1 / (X'.card : ℝ)) + σ) * (X'.card : ℝ) ^ 3) =
          (8 * ε + 16 * C₁ * (15 * Real.sqrt (h / θ + h + 1 / (X'.card : ℝ)) + σ)) * (X'.card : ℝ) ^ 3 := by ring
      have h4 : (8 * ε + 16 * C₁ * (15 * Real.sqrt (h / θ + h + 1 / (X'.card : ℝ)) + σ)) * (X'.card : ℝ) ^ 3 ≤
          (8 * ε + 16 * C₁ * (30 * θ + σ)) * (X'.card : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith only [h2]) (le_of_lt hn3_pos)
      have h5 : (8 * ε + 16 * C₁ * (30 * θ + σ)) * (X'.card : ℝ) ^ 3 =
          (8 * ε + 16 * C₁ * σ + 480 * C₁ * θ) * (X'.card : ℝ) ^ 3 := by ring
      calc 2 * ((Q_rot X' θ).card : ℝ)
          ≤ 2 * (4 * ε * (X'.card : ℝ) ^ 3 +
              8 * C₁ * (15 * Real.sqrt (h / θ + h + 1 / (X'.card : ℝ)) + σ) * (X'.card : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hrot_Q (by norm_num)
        _ = _ := h3
        _ ≤ _ := h4
        _ = _ := h5
    have h8eps : 8 * ε = 1 / 8 := by norm_num [ε]
    have hsum_coeff : 28 * θ + 636 * θ + 4 * θ + 480 * C₁ * θ = A * θ := by
      simp only [A]; ring
    have htot_coeff : 28 * θ + 636 * θ + 4 * θ + (8 * ε + 16 * C₁ * σ + 480 * C₁ * θ) ≤ 1 / 2 := by
      linarith only [h8eps, hσ_C₁, hθ_A, hsum_coeff]
    have htot : (28 * θ + 636 * θ + 4 * θ + (8 * ε + 16 * C₁ * σ + 480 * C₁ * θ)) * (X'.card : ℝ) ^ 3 ≤
        (1 / 2) * (X'.card : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right htot_coeff (le_of_lt hn3_pos)
    have hdist_sum : (28 * θ + 636 * θ + 4 * θ + (8 * ε + 16 * C₁ * σ + 480 * C₁ * θ)) * (X'.card : ℝ) ^ 3 =
        28 * θ * (X'.card : ℝ) ^ 3 + 636 * θ * (X'.card : ℝ) ^ 3 + 4 * θ * (X'.card : ℝ) ^ 3 +
        (8 * ε + 16 * C₁ * σ + 480 * C₁ * θ) * (X'.card : ℝ) ^ 3 := by ring
    obtain ⟨B, hB1, hB2⟩ : ∃ B : ℕ, distEnergy X' ≤
        B + 2 * ((Q_ge3 X' θ).card + (Q_tr X' θ).card + (Q_rot X' θ).card) ∧
        (B : ℝ) ≤ 4 * (X'.card : ℝ) ^ 2 * ((X'.card : ℝ) * (2 * θ + 4 * h) + 1) :=
      ⟨_, hE_split.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hQ_split) _), by convert hbad using 3⟩
    calc (distEnergy X' : ℝ)
        ≤ (B : ℝ) + 2 * (((Q_ge3 X' θ).card : ℝ) + ((Q_tr X' θ).card : ℝ) + ((Q_rot X' θ).card : ℝ)) := by
          exact_mod_cast hB1
      _ = (B : ℝ) + 2 * ((Q_ge3 X' θ).card : ℝ) + 2 * ((Q_tr X' θ).card : ℝ) +
            2 * ((Q_rot X' θ).card : ℝ) := by ring
      _ ≤ 28 * θ * (X'.card : ℝ) ^ 3 + 636 * θ * (X'.card : ℝ) ^ 3 + 4 * θ * (X'.card : ℝ) ^ 3 +
            (8 * ε + 16 * C₁ * σ + 480 * C₁ * θ) * (X'.card : ℝ) ^ 3 := by
          refine add_le_add (add_le_add (add_le_add (hB2.trans hbad_s) ?_) htr_s) hrot_s
          exact (mul_le_mul_of_nonneg_left hrich_Q (by norm_num)).trans hrich_s
      _ = _ := hdist_sum.symm
      _ ≤ _ := htot
  -- Lower bound from lem_Elow: E(X) > (1/2) * n³!
  have hE_low : (1 / 2) * (X.card : ℝ) ^ 3 < (distEnergy X : ℝ) := by
    have hlow := lem_Elow X
    have h1 : (X.card : ℝ) ^ 2 * ((X.card : ℝ) - 1) ^ 2 < ((1 + c) * (X.card : ℝ) / 2) * (distEnergy X : ℝ) := by
      have hlt' : (distinctDistances X : ℝ) < (1 + c) * (X.card : ℝ) / 2 := by linarith only [hD_lt]
      have hE_pos : 0 < (distEnergy X : ℝ) := by
        by_contra hle; push Not at hle
        have h2 : (2 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ X.card)
        have hsq : 0 < (X.card : ℝ) ^ 2 * ((X.card : ℝ) - 1) ^ 2 := by nlinarith only [h2]
        have hDnn : 0 ≤ (distinctDistances X : ℝ) := Nat.cast_nonneg _
        nlinarith only [hlow, hsq, hDnn, hle]
      calc (X.card : ℝ) ^ 2 * ((X.card : ℝ) - 1) ^ 2
          ≤ (distinctDistances X : ℝ) * (distEnergy X : ℝ) := hlow
        _ < ((1 + c) * (X.card : ℝ) / 2) * (distEnergy X : ℝ) :=
            mul_lt_mul_of_pos_right hlt' hE_pos
    -- Since c ≤ 1/2 and n ≥ 10: (1 + c)/2 ≤ 3/4, and (n - 1)² ≥ (9/10)² n² = 0.81 n² > (3/8) n²!
    have hn10R : (10 : ℝ) ≤ (X.card : ℝ) := by rw [hcard]; exact_mod_cast hn10
    have hfrac : (1 / 2) * ((1 + c) * (X.card : ℝ) / 2) * (X.card : ℝ) ^ 3 ≤
        (X.card : ℝ) ^ 2 * ((X.card : ℝ) - 1) ^ 2 := by
      have h9 : (9 / 10 : ℝ) * (X.card : ℝ) ≤ (X.card : ℝ) - 1 := by linarith only [hn10R]
      have hsq9 : (81 / 100 : ℝ) * (X.card : ℝ) ^ 2 ≤ ((X.card : ℝ) - 1) ^ 2 := by
        nlinarith only [h9, hn10R]
      have h38 : (1 / 2) * ((1 + c) / 2) ≤ 3 / 8 := by linarith only [hc_half]
      have hn4_nn : 0 ≤ (X.card : ℝ) ^ 4 := by positivity
      have hrew1 : (1 / 2) * ((1 + c) * (X.card : ℝ) / 2) * (X.card : ℝ) ^ 3 =
          ((1 / 2) * ((1 + c) / 2)) * (X.card : ℝ) ^ 4 := by ring
      have hrew2 : (X.card : ℝ) ^ 2 * ((81 / 100 : ℝ) * (X.card : ℝ) ^ 2) =
          (81 / 100 : ℝ) * (X.card : ℝ) ^ 4 := by ring
      have hmul_sq : (X.card : ℝ) ^ 2 * ((81 / 100 : ℝ) * (X.card : ℝ) ^ 2) ≤
          (X.card : ℝ) ^ 2 * ((X.card : ℝ) - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq9 (sq_nonneg _)
      nlinarith only [hrew1, hrew2, h38, hn4_nn, hmul_sq]
    have hcoeff_pos : 0 < (1 + c) * (X.card : ℝ) / 2 := by positivity
    nlinarith only [h1, hfrac, hcoeff_pos]
  rw [hE', hcard'] at hE_up
  linarith only [hE_up, hE_low]

/-- Erdős #655 (general-position variant) from Rudnev's point–plane incidence bound over `ℂ`
(`MP.HypRudnevC`) alone. Pham–Tran–Shen, Pach–de Zeeuw on conics and
Guth–Katz / Cardinal–Payne–Solomon are proved. -/
theorem erdos_655_general_position_of_rudnev (hR : MP.HypRudnevC) :
    erdos_655_general_position_stmt :=
  erdos_655_general_position_of_hypsq' thm_PTSq thm_PdZ2w hR CPS.hypCPS

end Erdos655

/-! Axiom audit. -/

#print axioms Erdos655.MP.lem_richplanes'
#print axioms Erdos655.erdos_655_general_position_of_hypsq'
#print axioms Erdos655.erdos_655_general_position_of_rudnev
