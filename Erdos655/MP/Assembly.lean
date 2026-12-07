module

public import Erdos655.Lines3D
public import Erdos655.MP.NearCircle
public import Erdos655.MP.PRNRW

@[expose] public section

/-!
# MP-lite L10: few rich planes for near-polygon sets

`lem_richplanes'` is the near-polygon form of `lem_richplanes` (Lines3D.lean). It assumes
`HypRudnevC` (through `prnrw_SE2`) in place of `HypMP`. Constants: `κ = min σ 1 / 2`,
`ε' = min ε 1`, `c₀ = κ⁸ ε' / 384`, `c' = min(1, c₀/(4 C_P), (c₀/(4 C_P))²) = (min 1 (c₀/(4 C_P)))²`,
`h₀ = min (1/5) (κ⁸ c' ε' / (8·10⁵ π²))`. For `σ ≤ 1` and `ε ≤ 1` these are the referee's values.
-/

open Finset EuclideanGeometry

namespace Erdos655.MP

/-- L10 arithmetic (`q = κ²`): L9's side conditions and its bound below `n q² c' ε' / 8 + 2`. -/
lemma l10_arith {q c' ε' h n : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 4) (hc'0 : 0 ≤ c') (hc' : c' ≤ 1)
    (hε'0 : 0 ≤ ε') (hε' : ε' ≤ 1) (hh0 : 0 ≤ h)
    (hh : h ≤ q ^ 4 * c' * ε' / (800000 * Real.pi ^ 2)) (hn : 0 ≤ n) :
    64 * h ≤ q / 4 ∧ 3072 * Real.pi ^ 2 * h ≤ (q / 2) ^ 2 ∧
      2 * (n * (4 * (3072 * Real.pi ^ 2 * h / (q / 2) ^ 2) + 12 * h) + 1) ≤
        n * (q ^ 2 * c' * ε') / 8 + 2 := by
  have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpos : 0 < 800000 * Real.pi ^ 2 := by positivity
  have hP : h * (800000 * Real.pi ^ 2) ≤ q ^ 4 * c' * ε' := (le_div_iff₀ hpos).mp hh
  have hce : c' * ε' ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hε' hc'0
    linarith
  have hq2 : q ^ 2 ≤ 1 / 16 := by
    have h1 := mul_le_mul hq hq hq0.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith [h1]
  have hW0 : 0 ≤ q ^ 2 * c' * ε' := by positivity
  have hq4W : q ^ 4 * c' * ε' ≤ q ^ 2 * c' * ε' / 16 := by
    have h1 := mul_le_mul_of_nonneg_right hq2 hW0
    linarith [h1]
  have hW1 : q ^ 2 * c' * ε' ≤ q ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hce (sq_nonneg q)
    linarith [h1]
  have hqq : q ^ 2 ≤ q / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hq hq0.le
    linarith [h1]
  have h9h : 9 * h ≤ Real.pi ^ 2 * h := mul_le_mul_of_nonneg_right hpi2 hh0
  have hPh : Real.pi ^ 2 * h ≤ q ^ 2 * c' * ε' / 12800000 := by linarith [hP, hq4W]
  refine ⟨by linarith [hPh, h9h, hW1, hqq], ?_, ?_⟩
  · have e : (q / 2) ^ 2 = q ^ 2 / 4 := by ring
    rw [e]
    linarith [hPh, hW1, sq_nonneg q]
  · have hq2' : 0 < (q / 2) ^ 2 := by positivity
    have hB : 3072 * Real.pi ^ 2 * h / (q / 2) ^ 2 ≤ 12288 * (q ^ 2 * c' * ε') / 800000 := by
      rw [div_le_iff₀ hq2']
      linarith [hP]
    have hnB := mul_le_mul_of_nonneg_left hB hn
    have hh' : h ≤ q ^ 2 * c' * ε' / 115200000 := by linarith [hPh, h9h]
    have hnh := mul_le_mul_of_nonneg_left hh' hn
    have hnW : 0 ≤ n * (q ^ 2 * c' * ε') := mul_nonneg hn hW0
    linarith [hnB, hnh, hnW]

/-- L10 energy step: L4 and `|S| ≥ ε' n`, `|Y| ≤ 2 n` give `c₀ |S|³ ≤ E(S)`. -/
lemma l10_energy_low {κ ε' s E Yc n : ℝ} (hL4 : κ ^ 8 * s ^ 4 ≤ 192 * Yc * E)
    (hYc : Yc ≤ 2 * n) (hE : 0 ≤ E) (hsn : ε' * n ≤ s) (hε' : 0 ≤ ε') (hs : 0 < s) :
    κ ^ 8 * ε' / 384 * s ^ 3 ≤ E := by
  have h1 : Yc * E ≤ 2 * n * E := mul_le_mul_of_nonneg_right hYc hE
  have h2 : ε' * n * E ≤ s * E := mul_le_mul_of_nonneg_right hsn hE
  have h3 : ε' * (κ ^ 8 * s ^ 4) ≤ ε' * (192 * Yc * E) := mul_le_mul_of_nonneg_left hL4 hε'
  have h4 : ε' * (Yc * E) ≤ ε' * (2 * n * E) := mul_le_mul_of_nonneg_left h1 hε'
  have h5 : κ ^ 8 * ε' / 384 * s ^ 3 * s ≤ E * s := by linarith [h2, h3, h4]
  exact le_of_mul_le_mul_right h5 hs

/-- L10, few large rotation classes: L4 against L5 with `V ≤ m² |S|` is impossible. -/
lemma l10_horiz {C_P c₀ κ m s E A1 Vr Hr n ε' : ℝ} (hC_P : 0 < C_P) (hκ0 : 0 < κ)
    (hc₀ : 0 < c₀) (hs : 0 < s) (hmc : C_P * m ≤ c₀ / 4) (hE_low : c₀ * s ^ 3 ≤ E)
    (hE_up : E ≤ C_P * (A1 + (Vr + Hr) * s ^ 2)) (hA1 : A1 ≤ m * s ^ 3)
    (hV : Vr * s ^ 2 ≤ m * s ^ 3) (hHk : Hr * κ ≤ 12) (hN : 24 * C_P < n * (κ * c₀ * ε'))
    (hsn : ε' * n ≤ s) : False := by
  have h1 : C_P * A1 ≤ C_P * (m * s ^ 3) := mul_le_mul_of_nonneg_left hA1 hC_P.le
  have h2 : C_P * (Vr * s ^ 2) ≤ C_P * (m * s ^ 3) := mul_le_mul_of_nonneg_left hV hC_P.le
  have h3 : C_P * m * s ^ 3 ≤ c₀ / 4 * s ^ 3 := mul_le_mul_of_nonneg_right hmc (by positivity)
  have hmid : c₀ * s ^ 3 / 2 ≤ C_P * Hr * s ^ 2 := by linarith [h1, h2, h3]
  have h4 := mul_le_mul_of_nonneg_left hmid hκ0.le
  have h5 : Hr * κ * (C_P * s ^ 2) ≤ 12 * (C_P * s ^ 2) :=
    mul_le_mul_of_nonneg_right hHk (by positivity)
  have h6 : 24 * C_P * s ^ 2 < n * (κ * c₀ * ε') * s ^ 2 :=
    mul_lt_mul_of_pos_right hN (by positivity)
  have h7 : ε' * n * (κ * c₀ * s ^ 2) ≤ s * (κ * c₀ * s ^ 2) :=
    mul_le_mul_of_nonneg_right hsn (by positivity)
  linarith [h4, h5, h6, h7]

/-- L10, one large rotation class: L8 against L9 is impossible for `n` large. -/
lemma l10_vert {q c' ε' s F T n U : ℝ} (hq : 0 < q) (hc' : 0 ≤ c') (hTlow : q * F / 2 - 1 ≤ T)
    (hTup : T * (q / 2) ≤ U) (hU : U ≤ n * (q ^ 2 * c' * ε') / 8 + 2) (hF : c' * s ≤ F)
    (hsn : ε' * n ≤ s) (hN : 4 * q + 16 < n * (q ^ 2 * c' * ε')) : False := by
  have h1 := mul_le_mul_of_nonneg_right hTlow (by positivity : (0 : ℝ) ≤ q / 2)
  have h2 := mul_le_mul_of_nonneg_left hF (sq_nonneg q)
  have h3 := mul_le_mul_of_nonneg_left hsn (by positivity : (0 : ℝ) ≤ q ^ 2 * c')
  linarith [h1, h2, h3]

open Classical in
/-- The rich planes give as many `σ |X|`-rich direct isometries of `Y = X ∪ R X`
(`H_Π ↦ R ∘ H_Π`, as in `lem_richplanes`). -/
lemma exists_rich_family {X : Finset ℝ²} {σ : ℝ} (hσ : 0 < σ) (hX : 0 < X.card)
    (Ps : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hPs : ∀ Pl ∈ Ps, IsPlane3D Pl ∧
      σ * (X.card : ℝ) ≤ (((by classical exact ((X ×ˢ X).filter fun pq =>
        (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card : ℕ)) : ℝ)) :
    ∃ S : Finset DirectIsom, S.card = Ps.card ∧
      ∀ g ∈ S, σ * (X.card : ℝ) ≤ (g.matchesCount (symY X) : ℝ) := by
  classical
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX
  have hex_H : ∀ Pl ∈ Ps, ∃ H : IndirectIsom,
      ∀ p q : ℝ², ((esLine p q : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))) ↔ q = H.apply p := by
    intro Pl hPl
    obtain ⟨hPl_dim, hcount⟩ := hPs Pl hPl
    have hpos : 0 < ((X ×ˢ X).filter fun pq =>
        (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card := by
      have : (0 : ℝ) < σ * (X.card : ℝ) := mul_pos hσ hX_pos
      have : (0 : ℝ) < (((X ×ˢ X).filter fun pq =>
        (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card : ℝ) :=
        lt_of_lt_of_le this hcount
      exact_mod_cast this
    obtain ⟨pq, hpq⟩ := Finset.card_pos.mp hpos
    exact exists_indirectIsom_of_plane hPl_dim ⟨pq.1, pq.2, (Finset.mem_filter.mp hpq).2⟩
  let H_of : AffineSubspace ℝ (Fin 3 → ℝ) → IndirectIsom := fun Pl =>
    if hP : Pl ∈ Ps then (hex_H Pl hP).choose else IndirectIsom.reflectX
  let g_of : AffineSubspace ℝ (Fin 3 → ℝ) → DirectIsom := fun Pl =>
    (H_of Pl).toDirectViaReflectX
  have hg_inj : Set.InjOn g_of (Ps : Set (AffineSubspace ℝ (Fin 3 → ℝ))) := by
    intro Pl₁ h₁ Pl₂ h₂ heq
    have hH_eq : H_of Pl₁ = H_of Pl₂ := IndirectIsom.toDirectViaReflectX_injective heq
    have hspec₁ := (hex_H Pl₁ h₁).choose_spec
    have hspec₂ := (hex_H Pl₂ h₂).choose_spec
    have h1' : H_of Pl₁ = (hex_H Pl₁ h₁).choose := by
      simp only [H_of, Finset.mem_coe.mp h₁, ↓reduceDIte]
    have h2' : H_of Pl₂ = (hex_H Pl₂ h₂).choose := by
      simp only [H_of, Finset.mem_coe.mp h₂, ↓reduceDIte]
    rw [← h1'] at hspec₁
    rw [← h2', ← hH_eq] at hspec₂
    exact plane_eq_of_same_indirectIsom (hPs Pl₁ h₁).1 (hPs Pl₂ h₂).1 hspec₁ hspec₂
  refine ⟨Ps.image g_of, Finset.card_image_of_injOn hg_inj, ?_⟩
  intro g hg
  obtain ⟨Pl, hPl, rfl⟩ := Finset.mem_image.mp hg
  have hspec := (hex_H Pl hPl).choose_spec
  have hH : H_of Pl = (hex_H Pl hPl).choose := by simp only [H_of, hPl, ↓reduceDIte]
  rw [← hH] at hspec
  have hcount_Pl := (hPs Pl hPl).2
  have hcard_le : ((X ×ˢ X).filter fun pq =>
      (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card ≤
      (g_of Pl).matchesCount (symY X) := by
    rw [← card_matchSet]
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro pq hpq
      obtain ⟨hprod, hline⟩ := Finset.mem_filter.mp hpq
      obtain ⟨hpX, hqX⟩ := Finset.mem_product.mp hprod
      have hq : pq.2 = (H_of Pl).apply pq.1 := (hspec pq.1 pq.2).mp hline
      have hR : IndirectIsom.reflectX.apply ((g_of Pl).apply pq.1) = pq.2 := by
        show IndirectIsom.reflectX.apply ((H_of Pl).toDirectViaReflectX.apply pq.1) = pq.2
        rw [IndirectIsom.apply_toDirectViaReflectX, IndirectIsom.reflectX_apply_self]
        exact hq.symm
      show pq.1 ∈ matchSet (g_of Pl) (symY X)
      refine mem_matchSet.mpr ⟨mem_symY.mpr (Or.inl hpX), mem_symY.mpr (Or.inr ?_)⟩
      rw [hR]
      exact hqX
    · intro pq₁ hpq₁ pq₂ hpq₂ hfst
      have hq₁ : pq₁.2 = (H_of Pl).apply pq₁.1 := (hspec _ _).mp (Finset.mem_filter.mp hpq₁).2
      have hq₂ : pq₂.2 = (H_of Pl).apply pq₂.1 := (hspec _ _).mp (Finset.mem_filter.mp hpq₂).2
      exact Prod.ext hfst (by rw [hq₁, hq₂, hfst])
  have hcard_leR : ((((X ×ˢ X).filter fun pq =>
      (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card : ℕ) : ℝ) ≤
      ((g_of Pl).matchesCount (symY X) : ℝ) := by exact_mod_cast hcard_le
  exact le_trans hcount_Pl hcard_leR

set_option maxHeartbeats 800000 in
open Classical in
/-- L10 (MP-lite): for `X` in general position within `h ≤ h₀` of the regular `n`-gon, fewer
than `ε |X|` planes hold `σ |X|` lines `esLine p q` (`p, q ∈ X`). `h₀` and `N₁` depend only on
`σ`, `ε` and the constant of `HypRudnevC`. -/
lemma lem_richplanes' (hR : HypRudnevC) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ h₀ > (0 : ℝ), ∃ N₁ : ℕ, ∀ (X : Finset ℝ²) (h : ℝ) (φ : X ≃ Fin X.card),
      InGeneralPosition (X : Set ℝ²) → N₁ ≤ X.card → 0 ≤ h → h ≤ h₀ →
      (∀ x : X, dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ h) →
      ∀ (Ps : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
        (∀ Pl ∈ Ps, IsPlane3D Pl ∧
          σ * (X.card : ℝ) ≤ (((by classical exact ((X ×ˢ X).filter fun pq =>
            (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card : ℕ)) : ℝ)) →
        (Ps.card : ℝ) < ε * (X.card : ℝ) := by
  classical
  obtain ⟨C_P, hC_P, hprnrw⟩ := prnrw_SE2 hR
  -- Constants, in the order `σ, ε, C_P → κ, ε' → c₀ → c' → h₀, N₁`
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min σ 1 / 2 := ⟨_, rfl⟩
  have hσ1 : 0 < min σ 1 := lt_min hσ one_pos
  have hκ0 : 0 < κ := by rw [hκ]; linarith only [hσ1]
  have hκ1 : κ ≤ 1 / 2 := by rw [hκ]; linarith only [min_le_right σ 1]
  have hκσ : 2 * κ ≤ σ := by rw [hκ]; linarith only [min_le_left σ 1]
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε 1 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := by rw [hε']; exact min_le_right _ _
  have hε'ε : ε' ≤ ε := by rw [hε']; exact min_le_left _ _
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = κ ^ 8 * ε' / 384 := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min 1 (c₀ / (4 * C_P)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min one_pos (by positivity)
  have hm1 : m ≤ 1 := by rw [hm]; exact min_le_left _ _
  have hmc : C_P * m ≤ c₀ / 4 := by
    have h1 : m ≤ c₀ / (4 * C_P) := by rw [hm]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = m ^ 2 := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; positivity
  have hc'm : c' ≤ m := by rw [hc', sq]; exact mul_le_of_le_one_left hm0.le hm1
  have hc'1 : c' ≤ 1 := hc'm.trans hm1
  have hq0 : 0 < κ ^ 2 := by positivity
  have hq1 : κ ^ 2 ≤ 1 / 4 := by
    have h1 := mul_le_mul hκ1 hκ1 hκ0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [sq]; linarith only [h1]
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (max (32 / κ ^ 2) (24 * C_P / (κ * c₀ * ε')))
    ((4 * κ ^ 2 + 16) / ((κ ^ 2) ^ 2 * c' * ε')))
  refine ⟨min (1 / 5) (κ ^ 8 * c' * ε' / (800000 * Real.pi ^ 2)),
    lt_min (by norm_num) (by positivity), N₁, ?_⟩
  intro X h φ hG hn hh0 hh hdist Ps hPs
  by_contra hge
  push Not at hge
  -- Size conditions from `N₁ ≤ |X|`
  have hB : max (max (32 / κ ^ 2) (24 * C_P / (κ * c₀ * ε')))
      ((4 * κ ^ 2 + 16) / ((κ ^ 2) ^ 2 * c' * ε')) < (X.card : ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast hn)
  have hB1 : 32 / κ ^ 2 < (X.card : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hB
  have hB2 : 24 * C_P / (κ * c₀ * ε') < (X.card : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hB
  have hB3 : (4 * κ ^ 2 + 16) / ((κ ^ 2) ^ 2 * c' * ε') < (X.card : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hB
  have hnpos : (0 : ℝ) < X.card := lt_of_le_of_lt (by positivity) hB1
  have hX0 : 0 < X.card := by exact_mod_cast hnpos
  have hN1 : 32 < (X.card : ℝ) * κ ^ 2 := (div_lt_iff₀ hq0).mp hB1
  have hN2 : 24 * C_P < (X.card : ℝ) * (κ * c₀ * ε') := (div_lt_iff₀ (by positivity)).mp hB2
  have hN3 : 4 * κ ^ 2 + 16 < (X.card : ℝ) * ((κ ^ 2) ^ 2 * c' * ε') :=
    (div_lt_iff₀ (by positivity)).mp hB3
  -- `h ≤ h₀`
  have hh5 : h ≤ 1 / 5 := hh.trans (min_le_left _ _)
  have hhk : h ≤ (κ ^ 2) ^ 4 * c' * ε' / (800000 * Real.pi ^ 2) := by
    have e : (κ ^ 2) ^ 4 = κ ^ 8 := by ring
    rw [e]; exact hh.trans (min_le_right _ _)
  obtain ⟨ha1, ha2, ha3⟩ := l10_arith hq0 hq1 hc'0.le hc'1 hε'0.le hε'1 hh0 hhk hnpos.le
  -- The rich family `S` on `Y = symY X`
  obtain ⟨S, hS_card, hS_rich⟩ := exists_rich_family hσ hX0 Ps hPs
  have hNY : (X.card : ℝ) ≤ ((symY X).card : ℝ) := by exact_mod_cast card_le_card_symY X
  have hYN : ((symY X).card : ℝ) ≤ 2 * (X.card : ℝ) := by exact_mod_cast card_symY_le X
  have hC : ∀ c r, 0 < r → ((symY X).filter fun p => dist p c = r).card ≤ 6 :=
    fun c r _ => card_symY_circle_le hG.2 c r
  have hS_κ : ∀ g ∈ S, κ * ((symY X).card : ℝ) ≤ (g.matchesCount (symY X) : ℝ) := by
    intro g hg
    have h1 := hS_rich g hg
    have h2 : κ * ((symY X).card : ℝ) ≤ κ * (2 * (X.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hYN hκ0.le
    have h3 : (2 * κ) * (X.card : ℝ) ≤ σ * (X.card : ℝ) := mul_le_mul_of_nonneg_right hκσ hnpos.le
    linarith only [h1, h2, h3]
  have hκY4 : 4 ≤ κ ^ 2 * ((symY X).card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hNY hq0.le
    linarith only [h1, hN1]
  have hκY2 : 2 ≤ κ * ((symY X).card : ℝ) := by
    have h1 : κ ^ 2 ≤ κ / 2 := by
      have h0 := mul_le_mul_of_nonneg_left hκ1 hκ0.le
      rw [sq]; linarith only [h0]
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (symY X).card)
    linarith only [h2, hκY4]
  have hsε : ε' * (X.card : ℝ) ≤ (S.card : ℝ) := by
    rw [hS_card]
    have h1 := mul_le_mul_of_nonneg_right hε'ε hnpos.le
    linarith only [h1, hge]
  have hs0 : (0 : ℝ) < S.card := lt_of_lt_of_le (mul_pos hε'0 hnpos) hsε
  -- L4: `c₀ |S|³ ≤ E(S)`
  have hL4 := grpEnergy_ge hC hκ0 hκY4 S hS_κ
  have hE0 : (0 : ℝ) ≤ (grpEnergy S : ℝ) := Nat.cast_nonneg _
  have hElow : c₀ * (S.card : ℝ) ^ 3 ≤ (grpEnergy S : ℝ) := by
    rw [hc₀]; exact l10_energy_low hL4 hYN hE0 hsε hε'0.le hs0
  -- L5 with `V` the largest rotation class and `H = ⌊12/κ⌋` (L3)
  obtain ⟨V, hVdef⟩ : ∃ V : ℕ, V = S.sup (fun g => (S.filter (·.rot = g.rot)).card) :=
    ⟨_, rfl⟩
  have hV : ∀ a : ℂ, (S.filter (·.rot = a)).card ≤ V := by
    intro a
    rcases (S.filter (·.rot = a)).eq_empty_or_nonempty with he | ⟨g, hg⟩
    · rw [he, Finset.card_empty]; exact Nat.zero_le _
    · obtain ⟨hgS, hga⟩ := Finset.mem_filter.mp hg
      subst hga
      rw [hVdef]
      exact Finset.le_sup (f := fun g : DirectIsom => (S.filter (·.rot = g.rot)).card) hgS
  obtain ⟨Hn, hHn⟩ : ∃ Hn : ℕ, Hn = ⌊12 / κ⌋₊ := ⟨_, rfl⟩
  have hH : ∀ z w : ℂ, (S.filter fun g => g.rot * z + g.trans = w).card ≤ Hn := by
    intro z w
    rw [hHn]
    exact Nat.le_floor (card_torusCoset_le hC hκY2 S hS_κ z w)
  have hHk : (Hn : ℝ) * κ ≤ 12 := by
    have h1 : (Hn : ℝ) ≤ 12 / κ := by rw [hHn]; exact Nat.floor_le (by positivity)
    rwa [le_div_iff₀ hκ0] at h1
  have hEup := hprnrw S V Hn hV hH
  by_cases hVs : (V : ℝ) < c' * S.card
  · -- Every rotation class is small: L4 against L5
    have hVle : (V : ℝ) ≤ m ^ 2 * S.card := by rw [← hc']; exact hVs.le
    have hsqrt : (V : ℝ) ^ (1 / 2 : ℝ) ≤ m * (S.card : ℝ) ^ (1 / 2 : ℝ) := by
      calc (V : ℝ) ^ (1 / 2 : ℝ) ≤ (m ^ 2 * S.card) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hVle (by norm_num)
        _ = (m ^ 2) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (sq_nonneg m) (Nat.cast_nonneg _)
        _ = m * (S.card : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hm0.le]
    have hsplit : (S.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (5 / 2 : ℝ) = (S.card : ℝ) ^ 3 := by
      rw [← Real.rpow_add hs0, show (1 / 2 : ℝ) + 5 / 2 = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hA1 : (V : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (5 / 2 : ℝ) ≤ m * (S.card : ℝ) ^ 3 := by
      calc (V : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (5 / 2 : ℝ)
          ≤ m * (S.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = m * (S.card : ℝ) ^ 3 := by rw [mul_assoc, hsplit]
    have hVs2 : (V : ℝ) * (S.card : ℝ) ^ 2 ≤ m * (S.card : ℝ) ^ 3 := by
      have hmm : m ^ 2 ≤ m := by rw [← hc']; exact hc'm
      have h1 : (V : ℝ) ≤ m * S.card :=
        hVle.trans (mul_le_mul_of_nonneg_right hmm (Nat.cast_nonneg _))
      calc (V : ℝ) * (S.card : ℝ) ^ 2 ≤ m * S.card * (S.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = m * (S.card : ℝ) ^ 3 := by ring
    exact l10_horiz hC_P hκ0 hc₀0 hs0 hmc hElow hEup hA1 hVs2 hHk hN2 hsε
  · -- A rotation class `F` has `≥ c' |S|` elements: L8 against L9
    push Not at hVs
    have hSne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hs0)
    obtain ⟨g₀, _, hg₀⟩ :=
      Finset.exists_mem_eq_sup S hSne (fun g => (S.filter (·.rot = g.rot)).card)
    rw [← hVdef] at hg₀
    have hFV : (S.filter (·.rot = g₀.rot)).card = V := hg₀.symm
    have hFrot : ∀ g ∈ S.filter (·.rot = g₀.rot), g.rot = g₀.rot :=
      fun g hg => (Finset.mem_filter.mp hg).2
    have hFrich : ∀ g ∈ S.filter (·.rot = g₀.rot),
        κ * ((symY X).card : ℝ) ≤ (g.matchesCount (symY X) : ℝ) :=
      fun g hg => hS_κ g (Finset.mem_filter.mp hg).1
    obtain ⟨T, hTlow, hT⟩ := many_rich_translations_of_vertical hκ0 _ hFrot hFrich
    have hlam : (0 : ℝ) < κ ^ 2 / 2 := by positivity
    have hsmall : 64 * h + 8 / (X.card : ℝ) ≤ κ ^ 2 / 2 := by
      have h8 : 8 / (X.card : ℝ) ≤ κ ^ 2 / 4 := by rw [div_le_iff₀ hnpos]; linarith only [hN1]
      linarith only [h8, ha1]
    have hTup := card_rich_translations_le φ hdist hh5 hX0 hlam hsmall ha2 T hT
    have hTup' := (le_div_iff₀ hlam).mp hTup
    have hFc : c' * (S.card : ℝ) ≤ ((S.filter (·.rot = g₀.rot)).card : ℝ) := by
      rw [hFV]; exact hVs
    exact l10_vert hq0 hc'0.le hTlow hTup' ha3 hFc hsε hN3

end Erdos655.MP
