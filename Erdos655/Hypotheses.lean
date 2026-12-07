module

public import Erdos655.Basic

@[expose] public section

open Filter Finset EuclideanGeometry

namespace Erdos655

/-!
# External theorems used by the proof of Erdős #655 (general-position variant)

Each definition states the corresponding published theorem matching its source paper:
- `HypPTS`: Pham–Tran–Shen (arXiv:2612.00068v1), Corollary 1.3
- `HypPdZ`: Pach–de Zeeuw (arXiv:1308.0177v4), Theorem 1.1
- `HypMP`: Mansfield–Passant (arXiv:2206.09740v2), Theorem 1.6
- `HypCPS`: Cardinal–Payne–Solomon (arXiv:1512.03236v2), Theorem 3.4
  (after Guth–Katz Theorem 2.11 and Sharir–Solomon)
-/

/-- Pham–Tran–Shen (arXiv:2612.00068v1), Corollary 1.3. -/
def HypPTS : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (P : Finset ℝ²) (k : ℝ), 3 ≤ P.card → 0 ≤ k →
      (∀ p ∈ P, ∀ q ∈ P, ∀ r ≥ 0,
        (closedDiskCount P p r : ℝ) - (closedDiskCount P q r : ℝ) ≤ k) →
      ∃ (θ₀ : ℝ) (φ : P ≃ Fin P.card),
        ∀ x : P,
          dist (x : ℝ²)
            (regPolygonVerts (centroid P) (Metric.diam (P : Set ℝ²) / 2) θ₀ P.card (φ x))
          ≤ C₀ * Metric.diam (P : Set ℝ²) * (k + 1) / (P.card : ℝ)

/-- Pach–de Zeeuw (arXiv:1308.0177v4), Theorem 1.1. -/
def HypPdZ : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c_d : ℝ, 0 < c_d ∧
    ∀ (f : MvPolynomial (Fin 2) ℝ), f ≠ 0 → f.totalDegree ≤ d →
      ¬ containsLine (polyZeroSet f) → ¬ containsCircle (polyZeroSet f) →
      ∀ (S : Finset ℝ²), 2 ≤ S.card → (S : Set ℝ²) ⊆ polyZeroSet f →
        c_d * (S.card : ℝ) ^ ((4 : ℝ) / 3) ≤ (distinctDistances S : ℝ)

open Classical in
/-- Mansfield–Passant (arXiv:2206.09740v2), Theorem 1.6. -/
def HypMP : Prop :=
  ∀ (κ₁ κ₂ : ℝ), 0 < κ₁ → 0 < κ₂ →
    ∃ (c' σ₀ : ℝ), 0 < c' ∧ 0 < σ₀ ∧ σ₀ ≤ 1 ∧
      ∀ (P : Finset ℝ²) (S : Finset DirectIsom),
        κ₁ * (P.card : ℝ) ≤ (S.card : ℝ) →
        (∀ g ∈ S, κ₂ * (P.card : ℝ) ≤ (g.matchesCount P : ℝ)) →
        (∃ L : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction = 1 ∧
          c' * (P.card : ℝ) ^ σ₀ ≤ ((P.filter fun p => p ∈ L).card : ℝ)) ∨
        (∃ (c : ℝ²) (r : ℝ), 0 < r ∧
          c' * (P.card : ℝ) ≤ ((P.filter fun p => dist p c = r).card : ℝ))

open Classical in
/-- Cardinal–Payne–Solomon (arXiv:1512.03236v2), Theorem 3.4
(Guth–Katz Theorem 2.11 / Sharir–Solomon). -/
def HypCPS : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (ℒ : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (s : ℝ), 0 ≤ s →
      (∀ L ∈ ℒ, IsLine3D L) →
      (∀ Pl : AffineSubspace ℝ (Fin 3 → ℝ), IsPlane3D Pl →
        ((ℒ.filter fun L : AffineSubspace ℝ (Fin 3 → ℝ) =>
          (L : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card : ℝ) ≤ s) →
      (∀ R : Set (Fin 3 → ℝ), IsRegulus R →
        ((ℒ.filter fun L : AffineSubspace ℝ (Fin 3 → ℝ) =>
          (L : Set (Fin 3 → ℝ)) ⊆ R).card : ℝ) ≤ s) →
      ∀ (P : Finset (Fin 3 → ℝ)),
        (∀ p ∈ P, 2 ≤ (ℒ.filter fun L => p ∈ L).card) →
        (P.card : ℝ) ≤ C₁ * ((ℒ.card : ℝ) ^ ((3 : ℝ) / 2) + s * (ℒ.card : ℝ))

/-- Qualitative form of `HypPTS` (the consequence used by the proof, paper r3 §3 remark):
for every `δ > 0` there are `η > 0` and `N` such that sets with `n ≥ N` points and disk-count
discrepancy `k ≤ η n` match a regular `n`-gon within `δ L`. It follows from `HypPTS`
(`hypPTSq_of_hypPTS`). -/
def HypPTSq : Prop :=
  ∀ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ N : ℕ,
    ∀ (P : Finset ℝ²) (k : ℝ), N ≤ P.card → 3 ≤ P.card → 0 ≤ k → k ≤ η * (P.card : ℝ) →
      (∀ p ∈ P, ∀ q ∈ P, ∀ r ≥ 0,
        (closedDiskCount P p r : ℝ) - (closedDiskCount P q r : ℝ) ≤ k) →
      ∃ (θ₀ : ℝ) (φ : P ≃ Fin P.card),
        ∀ x : P,
          dist (x : ℝ²)
            (regPolygonVerts (centroid P) (Metric.diam (P : Set ℝ²) / 2) θ₀ P.card (φ x))
          ≤ δ * Metric.diam (P : Set ℝ²)

/-- `HypPdZ` at degree `2` (conics), the only case the proof uses (`lem_conic`). -/
def HypPdZ2 : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ (f : MvPolynomial (Fin 2) ℝ), f ≠ 0 → f.totalDegree ≤ 2 →
      ¬ containsLine (polyZeroSet f) → ¬ containsCircle (polyZeroSet f) →
      ∀ (S : Finset ℝ²), 2 ≤ S.card → (S : Set ℝ²) ⊆ polyZeroSet f →
        c₂ * (S.card : ℝ) ^ ((4 : ℝ) / 3) ≤ (distinctDistances S : ℝ)

lemma hypPdZ2_of_hypPdZ (hPdZ : HypPdZ) : HypPdZ2 := hPdZ 2 (by norm_num)

/-- `HypPdZ2` with exponent `6/5`: the form `lem_conic` uses (any exponent above `1` serves). -/
def HypPdZ2w : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ (f : MvPolynomial (Fin 2) ℝ), f ≠ 0 → f.totalDegree ≤ 2 →
      ¬ containsLine (polyZeroSet f) → ¬ containsCircle (polyZeroSet f) →
      ∀ (S : Finset ℝ²), 2 ≤ S.card → (S : Set ℝ²) ⊆ polyZeroSet f →
        c₂ * (S.card : ℝ) ^ ((6 : ℝ) / 5) ≤ (distinctDistances S : ℝ)

lemma hypPdZ2w_of_hypPdZ2 (h : HypPdZ2) : HypPdZ2w := by
  obtain ⟨c₂, hc₂, hc⟩ := h
  refine ⟨c₂, hc₂, fun f hf hd hL hC S hS hSZ => le_trans ?_ (hc f hf hd hL hC S hS hSZ)⟩
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.card)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) hc₂.le

end Erdos655
