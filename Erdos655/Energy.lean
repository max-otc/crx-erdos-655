module

public import Erdos655.Lines3D

@[expose] public section

open Filter Finset EuclideanGeometry

namespace Erdos655

/-! ### Section 4.5–4.6 & Section 5: Two-match rotations and main theorem from the four hypotheses -/

set_option maxHeartbeats 1600000 in
open Classical in
/-- Lemma 4.9 (two-match rotations): bounding `Q_rot X θ` using `HypMP` and `HypCPS`. -/
lemma lem_rot {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hcps : ∀ (ℒ : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (s : ℝ), 0 ≤ s →
      (∀ L ∈ ℒ, IsLine3D L) →
      (∀ Pl : AffineSubspace ℝ (Fin 3 → ℝ), IsPlane3D Pl →
        ((ℒ.filter fun L : AffineSubspace ℝ (Fin 3 → ℝ) =>
          (L : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card : ℝ) ≤ s) →
      (∀ R : Set (Fin 3 → ℝ), IsRegulus R →
        ((ℒ.filter fun L : AffineSubspace ℝ (Fin 3 → ℝ) =>
          (L : Set (Fin 3 → ℝ)) ⊆ R).card : ℝ) ≤ s) →
      ∀ (P : Finset (Fin 3 → ℝ)),
        (∀ p ∈ P, 2 ≤ (ℒ.filter fun L => p ∈ L).card) →
        (P.card : ℝ) ≤ C₁ * ((ℒ.card : ℝ) ^ ((3 : ℝ) / 2) + s * (ℒ.card : ℝ)))
    {X : Finset ℝ²} (hV : IsValid X) (hX1 : 1 ≤ X.card)
    {σ ε : ℝ} (hσ : 0 < σ) (_hε : 0 < ε)
    (hrich : ∀ (Ps : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
      (∀ Pl ∈ Ps, IsPlane3D Pl ∧
        σ * (X.card : ℝ) ≤ (((by classical exact ((X ×ˢ X).filter fun pq =>
          (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card : ℕ)) : ℝ)) →
      (Ps.card : ℝ) < ε * (X.card : ℝ))
    (hM2 : (4 * max (maxOnConic X) 2 : ℝ) ≤ σ * (X.card : ℝ))
    {h θ : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 4) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 8)
    (hsqrt : 6 * Real.pi * Real.sqrt h ≤ θ)
    (hτ2 : 10 * Real.pi * h / θ + 1 / (X.card : ℝ) < 2)
    (φ : X ≃ Fin X.card)
    (hdist : ∀ x : X, dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ h)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 2) :
    ((Q_rot X θ).card : ℝ) ≤
      4 * ε * (X.card : ℝ) ^ 3 +
      8 * C₁ * (15 * Real.sqrt (h / θ + h + 1 / (X.card : ℝ)) + σ) * (X.card : ℝ) ^ 3 := by
  classical
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hn_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX1
  have hann : ∀ x ∈ X, 1 - h ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + h := by
    intro x hx
    have hnv : ‖unitPolygonVert X.card (φ ⟨x, hx⟩)‖ = 1 := by
      unfold unitPolygonVert regPolygonVerts
      simp only [zero_add, one_smul, norm_c2e]
      exact Complex.norm_exp_ofReal_mul_I _
    have hna := norm_and_ang_of_near_unit hnv (hdist ⟨x, hx⟩) (by linarith)
    exact ⟨hna.1, hna.2.1⟩
  -- Rich plane predicate on pairs `(p, q) ∈ X ×ˢ X`
  let isRichPlane (Pl : AffineSubspace ℝ (Fin 3 → ℝ)) : Prop :=
    IsPlane3D Pl ∧
      σ * (X.card : ℝ) ≤ (((X ×ˢ X).filter fun pq =>
        (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card : ℝ)
  let deleted := (X ×ˢ X).filter fun pq =>
    ∃ Pl : AffineSubspace ℝ (Fin 3 → ℝ), isRichPlane Pl ∧
      (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))
  let surviving := (X ×ˢ X).filter fun pq =>
    ¬ ∃ Pl : AffineSubspace ℝ (Fin 3 → ℝ), isRichPlane Pl ∧
      (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))
  -- Step 1: Bound `deleted.card ≤ ε * n²`
  have hdel_card : (deleted.card : ℝ) ≤ ε * (X.card : ℝ) ^ 2 := by
    let choosePl : ℝ² × ℝ² → AffineSubspace ℝ (Fin 3 → ℝ) := fun pq =>
      if h : ∃ Pl : AffineSubspace ℝ (Fin 3 → ℝ), isRichPlane Pl ∧
          (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))
      then h.choose else ⊥
    let Ps := deleted.image choosePl
    have hPs_rich : ∀ Pl ∈ Ps, isRichPlane Pl := by
      intro Pl hPl
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hPl
      have hex := (Finset.mem_filter.mp hpq).2
      simp only [choosePl, hex, ↓reduceDIte]
      exact hex.choose_spec.1
    have hPs_lt : (Ps.card : ℝ) < ε * (X.card : ℝ) := hrich Ps hPs_rich
    have hdel_sub : deleted ⊆ Ps.biUnion (fun Pl => (X ×ˢ X).filter fun pq =>
        (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))) := by
      intro pq hpq
      have hprod := (Finset.mem_filter.mp hpq).1
      have hex := (Finset.mem_filter.mp hpq).2
      refine Finset.mem_biUnion.mpr ⟨choosePl pq, Finset.mem_image_of_mem _ hpq,
        Finset.mem_filter.mpr ⟨hprod, ?_⟩⟩
      simp only [choosePl, hex, ↓reduceDIte]
      exact hex.choose_spec.2
    have hdel_nat : deleted.card ≤ Ps.card * X.card := by
      calc deleted.card
          ≤ (Ps.biUnion _).card := Finset.card_le_card hdel_sub
        _ ≤ ∑ Pl ∈ Ps, ((X ×ˢ X).filter fun pq =>
              (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card := Finset.card_biUnion_le
        _ ≤ ∑ _Pl ∈ Ps, X.card := Finset.sum_le_sum fun Pl hPl => card_esLines_in_plane_le X (hPs_rich Pl hPl).1
        _ = Ps.card * X.card := by rw [Finset.sum_const, smul_eq_mul]
    calc (deleted.card : ℝ) ≤ (Ps.card : ℝ) * (X.card : ℝ) := by exact_mod_cast hdel_nat
      _ ≤ (ε * (X.card : ℝ)) * (X.card : ℝ) := mul_le_mul_of_nonneg_right (le_of_lt hPs_lt) (le_of_lt hn_pos)
      _ = ε * (X.card : ℝ) ^ 2 := by ring
  -- Split Q_rot into Q_del (at least one of (p₁,q₁), (p₂,q₂) deleted) and Q_surv (both surviving)
  let Q_del := (Q_rot X θ).filter fun pq => (pq.1.1, pq.2.1) ∈ deleted ∨ (pq.1.2, pq.2.2) ∈ deleted
  let Q_surv := (Q_rot X θ).filter fun pq => (pq.1.1, pq.2.1) ∈ surviving ∧ (pq.1.2, pq.2.2) ∈ surviving
  have hQ_split : (Q_rot X θ).card ≤ Q_del.card + Q_surv.card := by
    have hsub : Q_rot X θ ⊆ Q_del ∪ Q_surv := by
      intro pq hpq
      have hpqE := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).1
      obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hpqE
      obtain ⟨hp₁, hp₂, _⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).1
      obtain ⟨hq₁, hq₂, _⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).2
      by_cases h1 : (pq.1.1, pq.2.1) ∈ deleted ∨ (pq.1.2, pq.2.2) ∈ deleted
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpq, h1⟩)
      · push Not at h1
        apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hpq, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hq₁⟩, ?_⟩
          intro hex; exact h1.1 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hq₁⟩, hex⟩)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₂, hq₂⟩, ?_⟩
          intro hex; exact h1.2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₂, hq₂⟩, hex⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  -- Step 2: Bound `Q_del.card ≤ 4 * ε * n³`
  have hQ_del_le : (Q_del.card : ℝ) ≤ 4 * ε * (X.card : ℝ) ^ 3 := by
    have hV' := (isValid_iff_sphereCount_le_two X).mp hV
    let Q_del1 := (Q_rot X θ).filter fun pq => (pq.1.1, pq.2.1) ∈ deleted
    let Q_del2 := (Q_rot X θ).filter fun pq => (pq.1.2, pq.2.2) ∈ deleted
    have hsub12 : Q_del ⊆ Q_del1 ∪ Q_del2 := by
      intro pq hpq
      obtain ⟨hqr, hdisj⟩ := Finset.mem_filter.mp hpq
      rcases hdisj with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqr, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqr, h2⟩)
    -- For each (p, q) ∈ deleted, at most 2 * n pairs in Q_rot have (p₁, q₁) = (p, q)
    have hfiber1 : ∀ pq₀ ∈ deleted, (Q_del1.filter fun pq => (pq.1.1, pq.2.1) = pq₀).card ≤ 2 * X.card := by
      intro ⟨p, q⟩ _
      have hsub : Q_del1.filter (fun pq => (pq.1.1, pq.2.1) = (p, q)) ⊆
          (X.erase p).biUnion (fun p' =>
            (X.filter fun q' => dist q q' = dist p p').image fun q' => ((p, p'), (q, q'))) := by
        intro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ hmem
        obtain ⟨hqd, heq⟩ := Finset.mem_filter.mp hmem
        have hp1 : p₁ = p := (Prod.mk.inj heq).1
        have hq1 : q₁ = q := (Prod.mk.inj heq).2
        subst hp1; subst hq1
        have hpqE := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqd).1).1).1
        obtain ⟨hprod, hd⟩ := Finset.mem_filter.mp hpqE
        obtain ⟨_, hp₂, hpne⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).1
        obtain ⟨_, hq₂, _⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).2
        exact Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_erase.mpr ⟨Ne.symm hpne, hp₂⟩,
          Finset.mem_image.mpr ⟨q₂, Finset.mem_filter.mpr ⟨hq₂, hd.symm⟩, rfl⟩⟩
      have hqX : q ∈ X := by
        by_cases hq : q ∈ X
        · exact hq
        · -- If q ∉ X then filter is empty
          exfalso; exact hq (Finset.mem_product.mp (Finset.mem_filter.mp ‹(p, q) ∈ deleted›).1).2
      calc (Q_del1.filter fun pq => (pq.1.1, pq.2.1) = (p, q)).card
          ≤ ((X.erase p).biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ p' ∈ X.erase p, ((X.filter fun q' => dist q q' = dist p p').image _).card := Finset.card_biUnion_le
        _ ≤ ∑ _p' ∈ X.erase p, 2 := by
            apply Finset.sum_le_sum
            intro p' hp'
            have hne : p ≠ p' := (Finset.mem_erase.mp hp').1.symm
            exact le_trans Finset.card_image_le (hV' q hqX (dist p p') (dist_pos.mpr hne))
        _ = 2 * (X.erase p).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * X.card := Nat.mul_le_mul_left 2 (Finset.card_erase_le)
    have hfiber2 : ∀ pq₀ ∈ deleted, (Q_del2.filter fun pq => (pq.1.2, pq.2.2) = pq₀).card ≤ 2 * X.card := by
      intro ⟨p, q⟩ hdel
      have hqX : q ∈ X := (Finset.mem_product.mp (Finset.mem_filter.mp hdel).1).2
      have hsub : Q_del2.filter (fun pq => (pq.1.2, pq.2.2) = (p, q)) ⊆
          (X.erase p).biUnion (fun p' =>
            (X.filter fun q' => dist q q' = dist p p').image fun q' => ((p', p), (q', q))) := by
        intro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ hmem
        obtain ⟨hqd, heq⟩ := Finset.mem_filter.mp hmem
        have hp2 : p₂ = p := (Prod.mk.inj heq).1
        have hq2 : q₂ = q := (Prod.mk.inj heq).2
        subst hp2; subst hq2
        have hpqE := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqd).1).1).1
        obtain ⟨hprod, hd⟩ := Finset.mem_filter.mp hpqE
        obtain ⟨hp₁, _, hpne⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).1
        obtain ⟨hq₁, _, _⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).2
        exact Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_erase.mpr ⟨hpne, hp₁⟩,
          Finset.mem_image.mpr ⟨q₁, Finset.mem_filter.mpr ⟨hq₁, by rw [dist_comm q₂ q₁, dist_comm p₂ p₁]; exact hd.symm⟩, rfl⟩⟩
      calc (Q_del2.filter fun pq => (pq.1.2, pq.2.2) = (p, q)).card
          ≤ ((X.erase p).biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ p' ∈ X.erase p, ((X.filter fun q' => dist q q' = dist p p').image _).card := Finset.card_biUnion_le
        _ ≤ ∑ _p' ∈ X.erase p, 2 := by
            apply Finset.sum_le_sum
            intro p' hp'
            have hne : p ≠ p' := (Finset.mem_erase.mp hp').1.symm
            exact le_trans Finset.card_image_le (hV' q hqX (dist p p') (dist_pos.mpr hne))
        _ = 2 * (X.erase p).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * X.card := Nat.mul_le_mul_left 2 (Finset.card_erase_le)
    have hQ1_le : Q_del1.card ≤ deleted.card * (2 * X.card) := by
      calc Q_del1.card
          = ∑ pq₀ ∈ deleted, (Q_del1.filter fun pq => (pq.1.1, pq.2.1) = pq₀).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext pq
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              constructor
              · intro h; exact ⟨(pq.1.1, pq.2.1), (Finset.mem_filter.mp h).2, h, rfl⟩
              · rintro ⟨_, _, h, _⟩; exact h
            · intro a _ b _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro pq h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ _pq₀ ∈ deleted, 2 * X.card := Finset.sum_le_sum hfiber1
        _ = deleted.card * (2 * X.card) := by rw [Finset.sum_const, smul_eq_mul]
    have hQ2_le : Q_del2.card ≤ deleted.card * (2 * X.card) := by
      calc Q_del2.card
          = ∑ pq₀ ∈ deleted, (Q_del2.filter fun pq => (pq.1.2, pq.2.2) = pq₀).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext pq
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              constructor
              · intro h; exact ⟨(pq.1.2, pq.2.2), (Finset.mem_filter.mp h).2, h, rfl⟩
              · rintro ⟨_, _, h, _⟩; exact h
            · intro a _ b _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro pq h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ _pq₀ ∈ deleted, 2 * X.card := Finset.sum_le_sum hfiber2
        _ = deleted.card * (2 * X.card) := by rw [Finset.sum_const, smul_eq_mul]
    have hQdel_nat : Q_del.card ≤ 4 * deleted.card * X.card := by
      have := le_trans (Finset.card_le_card hsub12) (Finset.card_union_le _ _)
      linarith
    calc (Q_del.card : ℝ) ≤ 4 * (deleted.card : ℝ) * (X.card : ℝ) := by exact_mod_cast hQdel_nat
      _ ≤ 4 * (ε * (X.card : ℝ) ^ 2) * (X.card : ℝ) := by nlinarith
      _ = 4 * ε * (X.card : ℝ) ^ 3 := by ring
  -- Step 3: Bound `Q_surv.card` via angular buckets `I_i^*` and `HypCPS`!
  set τ : ℝ := 10 * Real.pi * h / θ + 1 / (X.card : ℝ)
  have hτ_pos : 0 < τ := by positivity
  set ν : ℕ := Nat.floor (2 * Real.pi / τ)
  have hν_ge3 : 3 ≤ ν := by
    have h3 : (3 : ℝ) ≤ 2 * Real.pi / τ := by
      rw [le_div_iff₀ hτ_pos]; linarith [Real.pi_gt_three]
    exact Nat.le_floor h3
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  set w : ℝ := 2 * Real.pi / (ν : ℝ)
  have hw_ge : τ ≤ w := by
    have hle : (ν : ℝ) ≤ 2 * Real.pi / τ := Nat.floor_le (by positivity)
    rw [le_div_iff₀ hτ_pos] at hle
    exact (le_div_iff₀ hν_pos).mpr (by linarith)
  have hw_le : w ≤ 2 * τ := by
    have hlt : 2 * Real.pi / τ < (ν : ℝ) + 1 := Nat.lt_floor_add_one _
    have hν1 : (ν : ℝ) + 1 ≤ 2 * (ν : ℝ) := by
      have : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast (by omega : 1 ≤ ν)
      linarith
    have h2 : 2 * Real.pi / τ ≤ 2 * (ν : ℝ) := le_trans (le_of_lt hlt) hν1
    rw [div_le_iff₀ hτ_pos] at h2
    rw [div_le_iff₀ hν_pos]; linarith
  let α : Fin ν → Real.Angle := fun i => ((2 * Real.pi * (i : ℝ) / (ν : ℝ) : ℝ) : Real.Angle)
  let β : ℝ² × ℝ² → Real.Angle := fun pq => angOf pq.1 + angOf pq.2
  let ℒ_i : Fin ν → Finset (AffineSubspace ℝ (Fin 3 → ℝ)) := fun i =>
    (surviving.filter fun pq => distT (β pq) (α i) ≤ 3 * w / 2).image fun pq => esLine pq.1 pq.2
  -- Coverage: every γ : Real.Angle lies within w/2 of some α i
  have hcover_ang : ∀ γ : Real.Angle, ∃ i : Fin ν, distT γ (α i) ≤ w / 2 := by
    intro γ
    set t := γ.toReal
    -- Find nearest integer k = round(t / w), reduce mod ν
    let k : ℤ := round (t / w)
    let j : ℕ := Int.toNat (k % (ν : ℤ))
    have hνZ : (0 : ℤ) < (ν : ℤ) := by exact_mod_cast (by omega : 0 < ν)
    have hmod_nn : 0 ≤ k % (ν : ℤ) := Int.emod_nonneg k (ne_of_gt hνZ)
    have hmod_lt : k % (ν : ℤ) < (ν : ℤ) := Int.emod_lt_of_pos k hνZ
    have hj_lt : j < ν := by
      have : (j : ℤ) = k % (ν : ℤ) := Int.toNat_of_nonneg hmod_nn
      omega
    refine ⟨⟨j, hj_lt⟩, ?_⟩
    -- α ⟨j, hj_lt⟩ = (k * w : Real.Angle) because j ≡ k (mod ν) and ν * w = 2π!
    have hα_eq : α ⟨j, hj_lt⟩ = ((k * w : ℝ) : Real.Angle) := by
      have hdiv : k = (ν : ℤ) * (k / (ν : ℤ)) + (j : ℤ) := by
        have hjZ : (j : ℤ) = k % (ν : ℤ) := Int.toNat_of_nonneg hmod_nn
        rw [hjZ]; exact (Int.mul_ediv_add_emod k (ν : ℤ)).symm
      have hdiff : (k : ℝ) * w - 2 * Real.pi * (j : ℝ) / (ν : ℝ) = ((k / (ν : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        have hdivR : (k : ℝ) = (ν : ℝ) * ((k / (ν : ℤ) : ℤ) : ℝ) + (j : ℝ) := by exact_mod_cast hdiv
        rw [hdivR]
        simp only [w]
        field_simp [ne_of_gt hν_pos]
        ring
      simp only [α]
      rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      refine ⟨-(k / (ν : ℤ)), ?_⟩
      push_cast; linarith
    rw [hα_eq]
    have hγ_eq : γ = (t : Real.Angle) := (Real.Angle.coe_toReal γ).symm
    have hsub : γ - ((k * w : ℝ) : Real.Angle) = ((t - k * w : ℝ) : Real.Angle) := by
      rw [hγ_eq, Real.Angle.coe_sub]
    unfold distT
    rw [hsub]
    have hround : |t / w - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (t / w)
    have htw : |t - (k : ℝ) * w| ≤ w / 2 := by
      have hw_pos : 0 < w := by positivity
      have : t - (k : ℝ) * w = (t / w - (k : ℝ)) * w := by field_simp [ne_of_gt hw_pos]
      rw [this, abs_mul, abs_of_pos hw_pos]
      nlinarith
    exact le_trans (abs_toReal_coe_le_abs _) htw
  -- Sum of bucket sizes: ∑ i, (ℒ_i i).card ≤ 4 * n²
  have hsum_m : (∑ i : Fin ν, ((ℒ_i i).card : ℝ)) ≤ 4 * (X.card : ℝ) ^ 2 := by
    have hle_filt : ∀ i : Fin ν, (ℒ_i i).card ≤ (surviving.filter fun pq => distT (β pq) (α i) ≤ 3 * w / 2).card :=
      fun _ => Finset.card_image_le
    have hswap : ∑ i : Fin ν, (surviving.filter fun pq => distT (β pq) (α i) ≤ 3 * w / 2).card =
        ∑ pq ∈ surviving, (Finset.univ.filter fun i : Fin ν => distT (β pq) (α i) ≤ 3 * w / 2).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hper_pq : ∀ pq ∈ surviving,
        ((Finset.univ.filter fun i : Fin ν => distT (β pq) (α i) ≤ 3 * w / 2).card : ℝ) ≤ 4 := by
      intro pq _
      have hang_v : ∀ i : Fin ν, angOf (unitPolygonVert ν i) = α i := by
        intro i
        unfold angOf unitPolygonVert regPolygonVerts α
        simp only [zero_add, one_smul, e2c_c2e]
        rw [Complex.arg_exp_mul_I, ← Real.Angle.toReal_coe]
        exact Real.Angle.coe_toReal _
      have heq_filt : (Finset.univ.filter fun i : Fin ν => distT (β pq) (α i) ≤ 3 * w / 2) =
          (Finset.univ.filter fun i : Fin ν => distT (angOf (unitPolygonVert ν i)) (β pq) ≤ 3 * w / 2) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hang_v, distT_comm]
      rw [heq_filt]
      have hbound := card_unitPolygonVert_in_arc ν (by omega) (β pq) (r := 3 * w / 2) (by positivity)
      have hcalc : (ν : ℝ) * (2 * (3 * w / 2)) / (2 * Real.pi) + 1 = 4 := by
        simp only [w]; field_simp [ne_of_gt hν_pos, ne_of_gt hpi]; ring
      linarith
    have hsum_R : ∑ i : Fin ν, ((ℒ_i i).card : ℝ) ≤
        ∑ pq ∈ surviving, ((Finset.univ.filter fun i : Fin ν => distT (β pq) (α i) ≤ 3 * w / 2).card : ℝ) := by
      calc ∑ i : Fin ν, ((ℒ_i i).card : ℝ)
          ≤ ∑ i : Fin ν, ((surviving.filter fun pq => distT (β pq) (α i) ≤ 3 * w / 2).card : ℝ) :=
            Finset.sum_le_sum fun i _ => by exact_mod_cast hle_filt i
        _ = ∑ pq ∈ surviving, ((Finset.univ.filter fun i : Fin ν => distT (β pq) (α i) ≤ 3 * w / 2).card : ℝ) := by
            exact_mod_cast hswap
    calc ∑ i : Fin ν, ((ℒ_i i).card : ℝ)
        ≤ ∑ _pq ∈ surviving, (4 : ℝ) := le_trans hsum_R (Finset.sum_le_sum hper_pq)
      _ = 4 * (surviving.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 4 * (X.card : ℝ) ^ 2 := by
          have hsurv_le : surviving.card ≤ X.card ^ 2 := by
            calc surviving.card ≤ (X ×ˢ X).card := Finset.card_filter_le _ _
              _ = X.card ^ 2 := by rw [Finset.card_product, sq]
          have : (surviving.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by exact_mod_cast hsurv_le
          linarith
  -- Individual bucket size bound: (ℒ_i i).card ≤ 225 * n² * (h / θ + h + 1 / n)
  have hmi_le : ∀ i : Fin ν, ((ℒ_i i).card : ℝ) ≤
      225 * (X.card : ℝ) ^ 2 * (h / θ + h + 1 / (X.card : ℝ)) := by
    intro i
    let Bi := surviving.filter fun pq => distT (β pq) (α i) ≤ 3 * w / 2
    have hBi_sub : Bi ⊆ X.biUnion (fun p =>
        (X.filter fun q => distT (angOf q) (α i - angOf p) ≤ 3 * w / 2).image fun q => (p, q)) := by
      intro ⟨p, q⟩ hmem
      obtain ⟨hsurv, hdist_β⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hpX, hqX⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hsurv).1
      refine Finset.mem_biUnion.mpr ⟨p, hpX, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqX, ?_⟩, rfl⟩⟩
      have heq : distT (angOf q) (α i - angOf p) = distT (β (p, q)) (α i) := by
        unfold distT β; congr 2; abel
      rw [heq]; exact hdist_β
    have hBi_nat : Bi.card ≤ ∑ p ∈ X, (X.filter fun q => distT (angOf q) (α i - angOf p) ≤ 3 * w / 2).card := by
      calc Bi.card ≤ (X.biUnion _).card := Finset.card_le_card hBi_sub
        _ ≤ ∑ p ∈ X, ((X.filter fun q => distT (angOf q) (α i - angOf p) ≤ 3 * w / 2).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ X, (X.filter fun q => distT (angOf q) (α i - angOf p) ≤ 3 * w / 2).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hBi_R : (Bi.card : ℝ) ≤ (X.card : ℝ) * ((X.card : ℝ) * (3 * w + 4 * h) + 1) := by
      calc (Bi.card : ℝ)
          ≤ ∑ p ∈ X, ((X.filter fun q => distT (angOf q) (α i - angOf p) ≤ 3 * w / 2).card : ℝ) := by exact_mod_cast hBi_nat
        _ ≤ ∑ _p ∈ X, ((X.card : ℝ) * (2 * (3 * w / 2) + 4 * h) + 1) :=
            Finset.sum_le_sum fun p _ => card_in_arc_of_near_polygon (by linarith) φ hdist (α i - angOf p) (by positivity)
        _ = (X.card : ℝ) * ((X.card : ℝ) * (3 * w + 4 * h) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h3w : 3 * w + 4 * h + 1 / (X.card : ℝ) ≤ 225 * (h / θ + h + 1 / (X.card : ℝ)) := by
      have h6τ : 3 * w ≤ 60 * Real.pi * h / θ + 6 / (X.card : ℝ) := by
        have h1 : 3 * w ≤ 6 * τ := by linarith only [hw_le]
        have h2 : 6 * τ = 60 * Real.pi * h / θ + 6 / (X.card : ℝ) := by simp only [τ]; ring
        linarith only [h1, h2]
      have h60 : 60 * Real.pi * h / θ ≤ 225 * (h / θ) := by
        have hnn : 0 ≤ h / θ := by positivity
        have : 60 * Real.pi * h / θ = (60 * Real.pi) * (h / θ) := by ring
        rw [this]
        have hpi315 : Real.pi < 3.15 := Real.pi_lt_d2
        nlinarith only [hpi315, hnn]
      have h1n : 0 ≤ 1 / (X.card : ℝ) := by positivity
      have e6 : 6 / (X.card : ℝ) = 6 * (1 / (X.card : ℝ)) := by ring
      have hhθ : 0 ≤ h / θ := by positivity
      linarith only [h6τ, h60, hh0, h1n, e6, hhθ]
    calc ((ℒ_i i).card : ℝ) ≤ (Bi.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ (X.card : ℝ) * ((X.card : ℝ) * (3 * w + 4 * h) + 1) := hBi_R
      _ = (X.card : ℝ) ^ 2 * (3 * w + 4 * h + 1 / (X.card : ℝ)) := by
          field_simp [ne_of_gt hn_pos]
      _ ≤ (X.card : ℝ) ^ 2 * (225 * (h / θ + h + 1 / (X.card : ℝ))) :=
          mul_le_mul_of_nonneg_left h3w (by positivity)
      _ = 225 * (X.card : ℝ) ^ 2 * (h / θ + h + 1 / (X.card : ℝ)) := by ring
  -- Apply HypCPS to each bucket `ℒ_i i` on the set `P_i` of rotation points from `Q_surv`
  let R_surv := Q_surv.image pairIsom
  -- Each rotation `g ∈ R_surv` has `g.matchesCount X = 2`, so accounts for ≤ 2 pairs in Q_surv!
  have hQsurv_le_R : Q_surv.card ≤ 2 * R_surv.card := by
    have hfiber : ∀ g ∈ R_surv, (Q_surv.filter fun pq => pairIsom pq = g).card ≤ 2 := by
      intro g hg
      obtain ⟨pq₀, hpq₀, rfl⟩ := Finset.mem_image.mp hg
      have hm2 : (pairIsom pq₀).matchesCount X = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq₀).1).2.1
      let M := X.filter fun p => (pairIsom pq₀).apply p ∈ X
      have hM2 : M.card = 2 := hm2
      have hsub : Q_surv.filter (fun pq => pairIsom pq = pairIsom pq₀) ⊆
          M.offDiag.image fun s => (s, ((pairIsom pq₀).apply s.1, (pairIsom pq₀).apply s.2)) := by
        intro pq hpq
        obtain ⟨hqs, heq⟩ := Finset.mem_filter.mp hpq
        have hpqE := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqs).1).1).1
        have happ := pairIsom_apply_of_mem hpqE
        rw [heq] at happ
        obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hpqE
        obtain ⟨hp₁, hp₂, hpne⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).1
        obtain ⟨hq₁, hq₂, _⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).2
        exact Finset.mem_image.mpr ⟨pq.1, Finset.mem_offDiag.mpr
          ⟨Finset.mem_filter.mpr ⟨hp₁, happ.1 ▸ hq₁⟩, Finset.mem_filter.mpr ⟨hp₂, happ.2 ▸ hq₂⟩, hpne⟩,
          Prod.ext rfl (Prod.ext happ.1 happ.2)⟩
      calc (Q_surv.filter fun pq => pairIsom pq = pairIsom pq₀).card
          ≤ (M.offDiag.image _).card := Finset.card_le_card hsub
        _ ≤ M.offDiag.card := Finset.card_image_le
        _ = 2 := by rw [Finset.offDiag_card, hM2]
    calc Q_surv.card
        = ∑ g ∈ R_surv, (Q_surv.filter fun pq => pairIsom pq = g).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext pq
            simp only [R_surv, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
            constructor
            · intro h; exact ⟨pairIsom pq, ⟨pq, h, rfl⟩, h, rfl⟩
            · rintro ⟨_, _, h, _⟩; exact h
          · intro a _ b _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro pq h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ ≤ ∑ _g ∈ R_surv, 2 := Finset.sum_le_sum hfiber
      _ = 2 * R_surv.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Embed R_surv into ℝ³ via rotPhi (injective since every g ∈ R_surv has g.rot ≠ 1)
  let P_all := R_surv.image rotPhi
  have hP_all_card : P_all.card = R_surv.card := by
    refine Finset.card_image_of_injOn fun g₁ hg₁ g₂ hg₂ heq => ?_
    obtain ⟨pq₁, hpq₁, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨pq₂, hpq₂, rfl⟩ := Finset.mem_image.mp hg₂
    exact rotPhi_inj (Finset.mem_filter.mp (Finset.mem_filter.mp hpq₁).1).2.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hpq₂).1).2.2 heq
  -- Each pt ∈ P_all lies on at least 2 lines of some ℒ_i i!
  let P_i : Fin ν → Finset (Fin 3 → ℝ) := fun i =>
    P_all.filter fun pt => 2 ≤ ((ℒ_i i).filter fun L => pt ∈ L).card
  have hP_cover : P_all ⊆ Finset.univ.biUnion P_i := by
    intro pt hpt
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hpt
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hqr, hsurv1, hsurv2⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hks, _, hrot_ne1⟩ := Finset.mem_filter.mp hqr
    obtain ⟨hpqE, hΔ1, hΔ2, hopp⟩ := Finset.mem_filter.mp hks
    obtain ⟨hprod, hd⟩ := Finset.mem_filter.mp hpqE
    obtain ⟨hp₁, hp₂, hpne⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).1
    obtain ⟨hq₁, hq₂, _⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hprod).2
    have hsel := lem_select hh0 hh hθ0 hθ hsqrt (hann pq.1.1 hp₁) (hann pq.1.2 hp₂)
      (hann pq.2.1 hq₁) (hann pq.2.2 hq₂) hpne hd (hdiam pq.2.1 hq₁ pq.2.2 hq₂) ⟨hΔ1, hΔ2⟩
    have hβ_close : distT (β (pq.1.1, pq.2.1)) (β (pq.1.2, pq.2.2)) ≤ 10 * Real.pi * h / θ :=
      (hsel.2.2.2.2 hopp).1
    obtain ⟨i, hi⟩ := hcover_ang (β (pq.1.1, pq.2.1))
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hpt, ?_⟩⟩
    have hw_pos : 0 < w := div_pos (mul_pos two_pos hpi) hν_pos
    have hi1 : distT (β (pq.1.1, pq.2.1)) (α i) ≤ 3 * w / 2 := by linarith only [hi, hw_pos]
    have hi2 : distT (β (pq.1.2, pq.2.2)) (α i) ≤ 3 * w / 2 := by
      have htri := distT_triangle (β (pq.1.2, pq.2.2)) (β (pq.1.1, pq.2.1)) (α i)
      rw [distT_comm (β (pq.1.2, pq.2.2)) (β (pq.1.1, pq.2.1))] at htri
      have h10_τ : 10 * Real.pi * h / θ ≤ τ := by
        have hpos : (0 : ℝ) < 1 / (X.card : ℝ) := div_pos zero_lt_one hn_pos
        show 10 * Real.pi * h / θ ≤ 10 * Real.pi * h / θ + 1 / (X.card : ℝ)
        linarith only [hpos]
      have h10 : 10 * Real.pi * h / θ ≤ w := le_trans h10_τ hw_ge
      linarith only [htri, hi, hβ_close, h10]
    have hL1 : esLine pq.1.1 pq.2.1 ∈ ℒ_i i :=
      Finset.mem_image.mpr ⟨(pq.1.1, pq.2.1), Finset.mem_filter.mpr ⟨hsurv1, hi1⟩, rfl⟩
    have hL2 : esLine pq.1.2 pq.2.2 ∈ ℒ_i i :=
      Finset.mem_image.mpr ⟨(pq.1.2, pq.2.2), Finset.mem_filter.mpr ⟨hsurv2, hi2⟩, rfl⟩
    have hhapp := pairIsom_apply_of_mem hpqE
    have hm1 : rotPhi (pairIsom pq) ∈ esLine pq.1.1 pq.2.1 := (mem_esLine_rotPhi_iff hrot_ne1 _ _).mpr hhapp.1
    have hm2 : rotPhi (pairIsom pq) ∈ esLine pq.1.2 pq.2.2 := (mem_esLine_rotPhi_iff hrot_ne1 _ _).mpr hhapp.2
    have hLne : esLine pq.1.1 pq.2.1 ≠ esLine pq.1.2 pq.2.2 := fun h =>
      hpne (Prod.mk.inj (esLine_injective h)).1
    have h2sub : ({esLine pq.1.1 pq.2.1, esLine pq.1.2 pq.2.2} : Finset _) ⊆
        (ℒ_i i).filter fun L => rotPhi (pairIsom pq) ∈ L := by
      intro L hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hL1, hm1⟩
      · exact Finset.mem_filter.mpr ⟨hL2, hm2⟩
    calc 2 = ({esLine pq.1.1 pq.2.1, esLine pq.1.2 pq.2.2} : Finset _).card := (Finset.card_pair hLne).symm
      _ ≤ _ := Finset.card_le_card h2sub
  -- Bound each `(P_i i).card` by `HypCPS` with `s = σ * n`
  have hPi_cps : ∀ i : Fin ν,
      ((P_i i).card : ℝ) ≤ C₁ * (((ℒ_i i).card : ℝ) ^ ((3 : ℝ) / 2) + (σ * (X.card : ℝ)) * ((ℒ_i i).card : ℝ)) := by
    intro i
    refine hcps (ℒ_i i) (σ * (X.card : ℝ)) (by positivity) ?_ ?_ ?_ (P_i i) (fun pt hpt => (Finset.mem_filter.mp hpt).2)
    · intro L hL
      obtain ⟨pq, _, rfl⟩ := Finset.mem_image.mp hL
      exact isLine3D_esLine pq.1 pq.2
    · intro Pl hPl
      by_cases hrich_Pl : σ * (X.card : ℝ) ≤ (((X ×ˢ X).filter fun pq =>
          (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card : ℝ)
      · -- If Pl is rich, NO surviving line lies in Pl!
        have hemp : (ℒ_i i).filter (fun L : AffineSubspace ℝ (Fin 3 → ℝ) => (L : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro L hL hLsub
          obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hL
          have hns := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).2
          exact hns ⟨Pl, ⟨hPl, hrich_Pl⟩, hLsub⟩
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
      · push Not at hrich_Pl
        have hsub : (ℒ_i i).filter (fun L : AffineSubspace ℝ (Fin 3 → ℝ) => (L : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))) ⊆
            ((X ×ˢ X).filter fun pq => (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).image
              fun pq => esLine pq.1 pq.2 := by
          intro L hL
          obtain ⟨hLi, hLsub⟩ := Finset.mem_filter.mp hL
          obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hLi
          exact Finset.mem_image.mpr ⟨pq, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).1, hLsub⟩, rfl⟩
        have hnat := le_trans (Finset.card_le_card hsub) Finset.card_image_le
        exact le_trans (by exact_mod_cast hnat) (le_of_lt hrich_Pl)
    · intro R hR
      have hsub : (ℒ_i i).filter (fun L : AffineSubspace ℝ (Fin 3 → ℝ) => (L : Set (Fin 3 → ℝ)) ⊆ R) ⊆
          ((X ×ˢ X).filter fun pq => (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ R).image
            fun pq => esLine pq.1 pq.2 := by
        intro L hL
        obtain ⟨hLi, hLsub⟩ := Finset.mem_filter.mp hL
        obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hLi
        exact Finset.mem_image.mpr ⟨pq, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).1, hLsub⟩, rfl⟩
      have hnat := le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le) (lem_regulus X hR)
      exact le_trans (by exact_mod_cast hnat) hM2
  -- Sum over i : Fin ν
  have hQsurv_R : (Q_surv.card : ℝ) ≤
      8 * C₁ * (15 * Real.sqrt (h / θ + h + 1 / (X.card : ℝ)) + σ) * (X.card : ℝ) ^ 3 := by
    have hP_le_sum : (P_all.card : ℝ) ≤ ∑ i : Fin ν, ((P_i i).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hP_cover) Finset.card_biUnion_le
    set M := 15 * Real.sqrt (h / θ + h + 1 / (X.card : ℝ)) * (X.card : ℝ)
    have hM_nn : 0 ≤ M := by positivity
    have hpow32 : ∀ i : Fin ν, ((ℒ_i i).card : ℝ) ^ ((3 : ℝ) / 2) ≤ M * ((ℒ_i i).card : ℝ) := by
      intro i
      set m : ℝ := ((ℒ_i i).card : ℝ)
      have hm_nn : 0 ≤ m := Nat.cast_nonneg _
      have h32 : m ^ ((3 : ℝ) / 2) = Real.sqrt m * m := by
        rw [Real.sqrt_eq_rpow]
        have h1 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
        rw [← h1, Real.rpow_add' hm_nn (by norm_num), Real.rpow_one]
      rw [h32]
      apply mul_le_mul_of_nonneg_right _ hm_nn
      have hsq : m ≤ M ^ 2 := by
        have h225 : M ^ 2 = 225 * (X.card : ℝ) ^ 2 * (h / θ + h + 1 / (X.card : ℝ)) := by
          simp only [M]
          have hnn : 0 ≤ h / θ + h + 1 / (X.card : ℝ) := by positivity
          rw [mul_pow, mul_pow, Real.sq_sqrt hnn]; ring
        rw [h225]
        exact hmi_le i
      exact (Real.sqrt_le_left hM_nn).mpr hsq
    calc (Q_surv.card : ℝ)
        ≤ 2 * (R_surv.card : ℝ) := by exact_mod_cast hQsurv_le_R
      _ = 2 * (P_all.card : ℝ) := by rw [hP_all_card]
      _ ≤ 2 * ∑ i : Fin ν, ((P_i i).card : ℝ) := mul_le_mul_of_nonneg_left hP_le_sum (by norm_num)
      _ ≤ 2 * ∑ i : Fin ν, C₁ * (((ℒ_i i).card : ℝ) ^ ((3 : ℝ) / 2) + (σ * (X.card : ℝ)) * ((ℒ_i i).card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPi_cps i) (by norm_num)
      _ ≤ 2 * ∑ i : Fin ν, C₁ * ((M + σ * (X.card : ℝ)) * ((ℒ_i i).card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro i _
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₁)
          linarith [hpow32 i]
      _ = 2 * C₁ * (M + σ * (X.card : ℝ)) * ∑ i : Fin ν, ((ℒ_i i).card : ℝ) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 2 * C₁ * (M + σ * (X.card : ℝ)) * (4 * (X.card : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hsum_m (by positivity)
      _ = 8 * C₁ * (15 * Real.sqrt (h / θ + h + 1 / (X.card : ℝ)) + σ) * (X.card : ℝ) ^ 3 := by
          simp only [M]; ring
  have hsplit_R : ((Q_rot X θ).card : ℝ) ≤ (Q_del.card : ℝ) + (Q_surv.card : ℝ) := by
    exact_mod_cast hQ_split
  linarith

set_option maxHeartbeats 1600000 in
/-- Main theorem of Erdős #655 (general-position variant) assembled from the four external theorems
`HypPTS`, `HypPdZ`, `HypMP`, and `HypCPS`. -/
theorem erdos_655_general_position_of_hypsq
    (hPTSq : HypPTSq) (hPdZ : HypPdZ2w) (hMP : HypMP) (hCPS : HypCPS) :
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
  obtain ⟨N₁, hrich⟩ := lem_richplanes hMP hσ hε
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
  let η₀ : ℝ := min (1 / (10 ^ 9 : ℝ)) ((1 / (4 * A)) ^ 3)
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  have hη₀_small : η₀ ≤ 1 / (10 ^ 9 : ℝ) := min_le_left _ _
  have hη₀_A : η₀ ≤ (1 / (4 * A)) ^ 3 := min_le_right _ _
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
    (hrich X' hG' (by rw [hcard', hcard]; exact le_trans hN_ge.1 hn))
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

/-- Main theorem from the original four hypotheses (`HypPTS` implies `HypPTSq`). -/
theorem erdos_655_general_position_of_hyps
    (hPTS : HypPTS) (hPdZ : HypPdZ) (hMP : HypMP) (hCPS : HypCPS) :
    erdos_655_general_position_stmt :=
  erdos_655_general_position_of_hypsq (hypPTSq_of_hypPTS hPTS) (hypPdZ2w_of_hypPdZ2 (hypPdZ2_of_hypPdZ hPdZ)) hMP hCPS

end Erdos655
