module

public import Erdos655.PdZ.Algebra

@[expose] public section

open Finset EuclideanGeometry

namespace Erdos655.PdZ2

/-!
# PdZ2: B10

An affine map that sends a non-degenerate triangle to a congruent triangle is an isometry.
-/

lemma orth_of_gram {a b c d u0 u1 w0 w1 : ℝ} (hΔ : u0 * w1 - u1 * w0 ≠ 0)
    (hu : (a * u0 + b * u1) ^ 2 + (c * u0 + d * u1) ^ 2 = u0 ^ 2 + u1 ^ 2)
    (hw : (a * w0 + b * w1) ^ 2 + (c * w0 + d * w1) ^ 2 = w0 ^ 2 + w1 ^ 2)
    (huw : (a * (w0 - u0) + b * (w1 - u1)) ^ 2 + (c * (w0 - u0) + d * (w1 - u1)) ^ 2
      = (w0 - u0) ^ 2 + (w1 - u1) ^ 2) :
    a ^ 2 + c ^ 2 = 1 ∧ a * b + c * d = 0 ∧ b ^ 2 + d ^ 2 = 1 := by
  have hQu : (a ^ 2 + c ^ 2 - 1) * u0 ^ 2 + 2 * (a * b + c * d) * u0 * u1
      + (b ^ 2 + d ^ 2 - 1) * u1 ^ 2 = 0 := by linear_combination hu
  have hQw : (a ^ 2 + c ^ 2 - 1) * w0 ^ 2 + 2 * (a * b + c * d) * w0 * w1
      + (b ^ 2 + d ^ 2 - 1) * w1 ^ 2 = 0 := by linear_combination hw
  have hB : (a ^ 2 + c ^ 2 - 1) * u0 * w0 + (a * b + c * d) * (u0 * w1 + u1 * w0)
      + (b ^ 2 + d ^ 2 - 1) * u1 * w1 = 0 := by linear_combination (hu + hw - huw) / 2
  have hΔ2 : (u0 * w1 - u1 * w0) ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  have e1 : (a ^ 2 + c ^ 2 - 1) * (u0 * w1 - u1 * w0) ^ 2 = 0 := by
    linear_combination w1 ^ 2 * hQu - 2 * u1 * w1 * hB + u1 ^ 2 * hQw
  have e2 : (a * b + c * d) * (u0 * w1 - u1 * w0) ^ 2 = 0 := by
    linear_combination -(w0 * w1) * hQu + (u0 * w1 + u1 * w0) * hB - u0 * u1 * hQw
  have e3 : (b ^ 2 + d ^ 2 - 1) * (u0 * w1 - u1 * w0) ^ 2 = 0 := by
    linear_combination w0 ^ 2 * hQu - 2 * u0 * w0 * hB + u0 ^ 2 * hQw
  refine ⟨?_, (mul_eq_zero.mp e2).resolve_right hΔ2, ?_⟩
  · have := (mul_eq_zero.mp e1).resolve_right hΔ2; linarith
  · have := (mul_eq_zero.mp e3).resolve_right hΔ2; linarith

lemma rot_or_refl {a b c d : ℝ} (h1 : a ^ 2 + c ^ 2 = 1) (h2 : a * b + c * d = 0)
    (h3 : b ^ 2 + d ^ 2 = 1) : (b = -c ∧ d = a) ∨ (b = c ∧ d = -a) := by
  have hk : (a * d - b * c) ^ 2 = 1 := by
    linear_combination (b ^ 2 + d ^ 2) * h1 + h3 - (a * b + c * d) * h2
  have hb : b + (a * d - b * c) * c = 0 := by linear_combination (-b) * h1 + a * h2
  have hd : d - (a * d - b * c) * a = 0 := by linear_combination (-d) * h1 + c * h2
  have hk' : (a * d - b * c - 1) * (a * d - b * c + 1) = 0 := by linear_combination hk
  rcases mul_eq_zero.mp hk' with h | h
  · left
    have hk1 : a * d - b * c = 1 := by linarith
    rw [hk1] at hb hd
    constructor <;> linarith
  · right
    have hk1 : a * d - b * c = -1 := by linarith
    rw [hk1] at hb hd
    constructor <;> linarith

lemma norm_mk_eq_one {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) : ‖(⟨a, c⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  dsimp only
  rw [show a * a + c * c = 1 by linear_combination h, Real.sqrt_one]

lemma DirectIsom.apply_mk (a c t0 t1 : ℝ) (h : ‖(⟨a, c⟩ : ℂ)‖ = 1) (v : ℝ²) :
    (DirectIsom.mk ⟨a, c⟩ h ⟨t0, t1⟩).apply v
      = mk2 (a * v 0 - c * v 1 + t0) (c * v 0 + a * v 1 + t1) := by
  apply pt_ext <;> simp [DirectIsom.apply, c2e, e2c] <;> ring

lemma IndirectIsom.apply_mk (a c t0 t1 : ℝ) (h : ‖(⟨a, c⟩ : ℂ)‖ = 1) (v : ℝ²) :
    (IndirectIsom.mk ⟨a, c⟩ h ⟨t0, t1⟩).apply v
      = mk2 (a * v 0 + c * v 1 + t0) (c * v 0 - a * v 1 + t1) := by
  apply pt_ext <;> simp [IndirectIsom.apply, c2e, e2c] <;> ring

/-- **B10.** -/
lemma isometry_of_triangle (τ : ℝ² →ᵃ[ℝ] ℝ²) {s p : Fin 3 → ℝ²}
    (hnc : ¬ Collinear ℝ (Set.range s)) (hτ : ∀ i, τ (s i) = p i)
    (hd : ∀ i j, dist (p i) (p j) = dist (s i) (s j)) :
    (∃ g : DirectIsom, ⇑τ = g.apply) ∨ (∃ g : IndirectIsom, ⇑τ = g.apply) := by
  obtain ⟨a, b, t0, h0'⟩ := isAff_affineMap τ 0
  obtain ⟨c, d, t1, h1'⟩ := isAff_affineMap τ 1
  have h0 : ∀ v, τ v 0 = a * v 0 + b * v 1 + t0 := fun v => h0' v
  have h1 : ∀ v, τ v 1 = c * v 0 + d * v 1 + t1 := fun v => h1' v
  have hΔ : (s 1 0 - s 0 0) * (s 2 1 - s 0 1) - (s 1 1 - s 0 1) * (s 2 0 - s 0 0) ≠ 0 :=
    fun h => hnc (collinear_range_of_det3 h)
  have hsq : ∀ i j, (τ (s i) 0 - τ (s j) 0) ^ 2 + (τ (s i) 1 - τ (s j) 1) ^ 2
      = (s i 0 - s j 0) ^ 2 + (s i 1 - s j 1) ^ 2 := fun i j => by
    rw [hτ, hτ]; exact dist_eq_dist_iff.mp (hd i j)
  have hu := hsq 1 0
  have hw := hsq 2 0
  have huw := hsq 2 1
  simp only [h0, h1] at hu hw huw
  obtain ⟨o1, o2, o3⟩ := orth_of_gram (a := a) (b := b) (c := c) (d := d)
    (u0 := s 1 0 - s 0 0) (u1 := s 1 1 - s 0 1) (w0 := s 2 0 - s 0 0) (w1 := s 2 1 - s 0 1) hΔ
    (by linear_combination hu) (by linear_combination hw) (by linear_combination huw)
  have hn := norm_mk_eq_one o1
  rcases rot_or_refl o1 o2 o3 with ⟨hb, hdd⟩ | ⟨hb, hdd⟩
  · left
    refine ⟨⟨⟨a, c⟩, hn, ⟨t0, t1⟩⟩, funext fun v => ?_⟩
    rw [DirectIsom.apply_mk]
    apply pt_ext
    · rw [h0, mk2_apply0, hb] <;> ring
    · rw [h1, mk2_apply1, hdd] <;> ring
  · right
    refine ⟨⟨⟨a, c⟩, hn, ⟨t0, t1⟩⟩, funext fun v => ?_⟩
    rw [IndirectIsom.apply_mk]
    apply pt_ext
    · rw [h0, mk2_apply0, hb] <;> ring
    · rw [h1, mk2_apply1, hdd] <;> ring

end Erdos655.PdZ2
