module

public import Erdos655.Setup

@[expose] public section

open Finset EuclideanGeometry

namespace Erdos655.PdZ2

/-!
# PdZ2: algebra of a conic

* B1 `Conic.not_collinear`: a line meets the conic in at most two points.
* B2 `Conic.eq_smul_of_five`, `Conic.vanish_of_five`: the five-point lemma.
* B3 `Conic.sphere_card_le_four`, `Conic.mapsTo_of_five`.

Most proofs run through `IsQ`, the functions `ℝ² → ℝ` given by a polynomial of degree `≤ 2`.
-/

/-- Standing hypotheses on the conic `f`. -/
structure Conic (f : MvPolynomial (Fin 2) ℝ) : Prop where
  ne : f ≠ 0
  deg : f.totalDegree ≤ 2
  noLine : ¬ containsLine (polyZeroSet f)
  noCircle : ¬ containsCircle (polyZeroSet f)

/-! ## Points of `ℝ²` -/

/-- The point `(x, y)`. -/
noncomputable def mk2 (x y : ℝ) : ℝ² := !₂[x, y]

@[simp] lemma mk2_apply0 (x y : ℝ) : mk2 x y 0 = x := by simp [mk2]
@[simp] lemma mk2_apply1 (x y : ℝ) : mk2 x y 1 = y := by simp [mk2]

lemma pt_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma pt_eq_iff {p q : ℝ²} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
  ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun h => pt_ext h.1 h.2⟩

lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma dist_eq_dist_iff {a b c d : ℝ²} :
    dist a b = dist c d ↔
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = (c 0 - d 0) ^ 2 + (c 1 - d 1) ^ 2 := by
  rw [← dist_sq, ← dist_sq]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).symm

/-- Squared distance from `c`, written as a product (for `IsQ`). -/
noncomputable def sqd (c v : ℝ²) : ℝ := (v 0 - c 0) * (v 0 - c 0) + (v 1 - c 1) * (v 1 - c 1)

lemma sqd_eq (c v : ℝ²) : sqd c v = dist v c ^ 2 := by
  rw [dist_sq]; unfold sqd; ring

/-- Twice the signed area of the triangle `p q r`. -/
noncomputable def det3 (p q r : ℝ²) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

lemma exists_eq_of_det3 {p q r : ℝ²} (h : det3 p q r = 0) (hqp : q ≠ p) :
    ∃ t : ℝ, r = p + t • (q - p) := by
  unfold det3 at h
  by_cases h0 : q 0 = p 0
  · have h1 : q 1 - p 1 ≠ 0 := by
      intro h1; apply hqp; exact pt_ext h0 (by linarith)
    have hr0 : r 0 = p 0 := by
      rw [h0, sub_self, zero_mul, zero_sub, neg_eq_zero] at h
      have := (mul_eq_zero.mp h).resolve_left h1
      linarith
    refine ⟨(r 1 - p 1) / (q 1 - p 1), pt_ext ?_ ?_⟩
    · simp [hr0, h0]
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]; ring
  · have h0' : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0
    refine ⟨(r 0 - p 0) / (q 0 - p 0), pt_ext ?_ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h0']; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have : (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) = r 1 - p 1 := by
        rw [div_mul_eq_mul_div, div_eq_iff h0']; linear_combination -h
      linarith

lemma det3_eq_zero_of_collinear {s : Set ℝ²} (hs : Collinear ℝ s) {p q r : ℝ²}
    (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) : det3 p q r = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp).mp hs
  obtain ⟨a, ha⟩ := hv q hq
  obtain ⟨b, hb⟩ := hv r hr
  rw [vadd_eq_add] at ha hb
  have hq0 : q 0 = a * v 0 + p 0 := by rw [ha]; simp
  have hq1 : q 1 = a * v 1 + p 1 := by rw [ha]; simp
  have hr0 : r 0 = b * v 0 + p 0 := by rw [hb]; simp
  have hr1 : r 1 = b * v 1 + p 1 := by rw [hb]; simp
  unfold det3; rw [hq0, hq1, hr0, hr1]; ring

lemma collinear_range_of_det3 {s : Fin 3 → ℝ²} (h : det3 (s 0) (s 1) (s 2) = 0) :
    Collinear ℝ (Set.range s) := by
  rw [collinear_iff_of_mem (Set.mem_range_self 0)]
  by_cases h10 : s 1 = s 0
  · refine ⟨s 2 - s 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [h10]⟩
    · exact ⟨1, by simp⟩
  · obtain ⟨t, ht⟩ := exists_eq_of_det3 h h10
    refine ⟨s 1 - s 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨t, ?_⟩
      show s 2 = _
      rw [ht, vadd_eq_add, add_comm]

lemma containsLine_of_forall {S : Set ℝ²} (p v : ℝ²) (hv : v ≠ 0)
    (h : ∀ μ : ℝ, p + μ • v ∈ S) : containsLine S := by
  refine ⟨AffineSubspace.mk' p (ℝ ∙ v), ?_, ?_⟩
  · rw [AffineSubspace.direction_mk', finrank_span_singleton hv]
  · intro q hq
    rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hq
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hq
    have : q = p + a • v := by rw [ha, vsub_eq_sub]; abel
    rw [this]; exact h a

/-! ## Polynomials of degree two -/

/-- Value of `g` at a point. -/
noncomputable def fv (g : MvPolynomial (Fin 2) ℝ) (p : ℝ²) : ℝ :=
  MvPolynomial.eval (fun i => p i) g

/-- Value of `g` at `(x, y)`. -/
noncomputable def ev (g : MvPolynomial (Fin 2) ℝ) (x y : ℝ) : ℝ := MvPolynomial.eval ![x, y] g

lemma fv_eq_ev (g : MvPolynomial (Fin 2) ℝ) (p : ℝ²) : fv g p = ev g (p 0) (p 1) := by
  have h : (fun i => p i) = ![p 0, p 1] := by funext i; fin_cases i <;> simp
  unfold fv ev; rw [h]

/-- The six coefficients of a polynomial of degree `≤ 2`, read off from values. -/
noncomputable def c00 (g : MvPolynomial (Fin 2) ℝ) : ℝ := ev g 0 0
noncomputable def c10 (g : MvPolynomial (Fin 2) ℝ) : ℝ := (ev g 1 0 - ev g (-1) 0) / 2
noncomputable def c20 (g : MvPolynomial (Fin 2) ℝ) : ℝ := (ev g 1 0 + ev g (-1) 0) / 2 - ev g 0 0
noncomputable def c01 (g : MvPolynomial (Fin 2) ℝ) : ℝ := (ev g 0 1 - ev g 0 (-1)) / 2
noncomputable def c02 (g : MvPolynomial (Fin 2) ℝ) : ℝ := (ev g 0 1 + ev g 0 (-1)) / 2 - ev g 0 0
noncomputable def c11 (g : MvPolynomial (Fin 2) ℝ) : ℝ := ev g 1 1 - ev g 1 0 - ev g 0 1 + ev g 0 0

lemma ev_eq {g : MvPolynomial (Fin 2) ℝ} (hg : g.totalDegree ≤ 2) (x y : ℝ) :
    ev g x y = c00 g + c10 g * x + c01 g * y + c20 g * x ^ 2 + c11 g * x * y + c02 g * y ^ 2 := by
  obtain ⟨a00, a10, a01, a20, a11, a02, h, -⟩ := eval_deg_le_two g hg
  simp only [c00, c10, c20, c01, c02, c11, ev, h]
  ring

lemma fv_eq {g : MvPolynomial (Fin 2) ℝ} (hg : g.totalDegree ≤ 2) (p : ℝ²) :
    fv g p = c00 g + c10 g * p 0 + c01 g * p 1 + c20 g * p 0 ^ 2 + c11 g * p 0 * p 1
      + c02 g * p 1 ^ 2 := by
  rw [fv_eq_ev, ev_eq hg]

/-- `x`-component of the gradient of `g` at `p`. -/
noncomputable def gx (g : MvPolynomial (Fin 2) ℝ) (p : ℝ²) : ℝ :=
  c10 g + 2 * c20 g * p 0 + c11 g * p 1
/-- `y`-component of the gradient of `g` at `p`. -/
noncomputable def gy (g : MvPolynomial (Fin 2) ℝ) (p : ℝ²) : ℝ :=
  c01 g + c11 g * p 0 + 2 * c02 g * p 1
/-- Quadratic part of `g` at `v`. -/
noncomputable def qf (g : MvPolynomial (Fin 2) ℝ) (v : ℝ²) : ℝ :=
  c20 g * v 0 ^ 2 + c11 g * v 0 * v 1 + c02 g * v 1 ^ 2

lemma fv_line {g : MvPolynomial (Fin 2) ℝ} (hg : g.totalDegree ≤ 2) (p v : ℝ²) (μ : ℝ) :
    fv g (p + μ • v) = fv g p + μ * (gx g p * v 0 + gy g p * v 1) + μ ^ 2 * qf g v := by
  rw [fv_eq hg, fv_eq hg]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gx, gy, qf]
  ring

lemma quad_three_roots {α β γ r1 r2 r3 : ℝ} (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (h1 : α + β * r1 + γ * r1 ^ 2 = 0) (h2 : α + β * r2 + γ * r2 ^ 2 = 0)
    (h3 : α + β * r3 + γ * r3 ^ 2 = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have e12 : β + γ * (r1 + r2) = 0 := by
    have : (r1 - r2) * (β + γ * (r1 + r2)) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
  have e13 : β + γ * (r1 + r3) = 0 := by
    have : (r1 - r3) * (β + γ * (r1 + r3)) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)
  have hγ : γ = 0 := by
    have : γ * (r2 - r3) = 0 := by linear_combination e12 - e13
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h23)
  have hβ : β = 0 := by rw [hγ] at e12; linarith
  refine ⟨?_, hβ, hγ⟩
  rw [hβ, hγ] at h1; linarith

/-- A degree-two polynomial with three zeros on a line vanishes on the line. -/
lemma line_vanish {g : MvPolynomial (Fin 2) ℝ} (hg : g.totalDegree ≤ 2) (p v : ℝ²)
    {r1 r2 r3 : ℝ} (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (h1 : fv g (p + r1 • v) = 0) (h2 : fv g (p + r2 • v) = 0) (h3 : fv g (p + r3 • v) = 0) :
    ∀ μ : ℝ, fv g (p + μ • v) = 0 := by
  rw [fv_line hg] at h1 h2 h3
  obtain ⟨ha, hb, hc⟩ := quad_three_roots (α := fv g p) (β := gx g p * v 0 + gy g p * v 1)
    (γ := qf g v) h12 h13 h23 (by linear_combination h1) (by linear_combination h2)
    (by linear_combination h3)
  intro μ
  rw [fv_line hg, ha, hb, hc]; ring

/-! ## B1: no three collinear points -/

lemma Conic.det3_ne_zero {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {x y z : ℝ²}
    (hx : x ∈ polyZeroSet f) (hy : y ∈ polyZeroSet f) (hz : z ∈ polyZeroSet f)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : det3 x y z ≠ 0 := by
  intro h
  obtain ⟨t, ht⟩ := exists_eq_of_det3 h (Ne.symm hxy)
  have ht0 : t ≠ 0 := by
    rintro rfl; apply hxz; rw [ht]; simp
  have ht1 : t ≠ 1 := by
    rintro rfl; apply hyz; rw [ht]; simp
  have hv : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have e0 : fv f (x + (0 : ℝ) • (y - x)) = 0 := by rw [zero_smul, add_zero]; exact hx
  have e1 : fv f (x + (1 : ℝ) • (y - x)) = 0 := by
    rw [show x + (1 : ℝ) • (y - x) = y by simp]; exact hy
  have e2 : fv f (x + t • (y - x)) = 0 := by rw [← ht]; exact hz
  have hall := line_vanish hf.deg x (y - x) zero_ne_one (Ne.symm ht0) (Ne.symm ht1) e0 e1 e2
  exact hf.noLine (containsLine_of_forall x (y - x) hv hall)

/-- **B1.** -/
lemma Conic.not_collinear {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {x y z : ℝ²}
    (hx : x ∈ polyZeroSet f) (hy : y ∈ polyZeroSet f) (hz : z ∈ polyZeroSet f)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : ¬ Collinear ℝ ({x, y, z} : Set ℝ²) := fun hc =>
  hf.det3_ne_zero hx hy hz hxy hxz hyz
    (det3_eq_zero_of_collinear hc (by simp) (by simp) (by simp))

/-! ## Quadratic functions -/

/-- Affine functions `ℝ² → ℝ`. -/
def IsAff (F : ℝ² → ℝ) : Prop := ∃ a b c : ℝ, ∀ v, F v = a * v 0 + b * v 1 + c

/-- Functions `ℝ² → ℝ` given by a polynomial of degree `≤ 2`. -/
def IsQ (F : ℝ² → ℝ) : Prop :=
  ∃ g : MvPolynomial (Fin 2) ℝ, g.totalDegree ≤ 2 ∧ ∀ v, F v = fv g v

/-- The polynomial `a X₀ + b X₁ + c`. -/
noncomputable def affP (a b c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c

lemma fv_affP (a b c : ℝ) (v : ℝ²) : fv (affP a b c) v = a * v 0 + b * v 1 + c := by
  simp [fv, affP]

lemma totalDegree_affP_le (a b c : ℝ) : (affP a b c).totalDegree ≤ 1 := by
  unfold affP
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
  · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])

lemma fv_add (f g : MvPolynomial (Fin 2) ℝ) (v : ℝ²) : fv (f + g) v = fv f v + fv g v := by
  simp [fv]

lemma fv_mul (f g : MvPolynomial (Fin 2) ℝ) (v : ℝ²) : fv (f * g) v = fv f v * fv g v := by
  simp [fv]

lemma fv_C (c : ℝ) (v : ℝ²) : fv (MvPolynomial.C c) v = c := by simp [fv]

lemma IsQ.congr {F G : ℝ² → ℝ} (hF : IsQ F) (h : ∀ v, G v = F v) : IsQ G := by
  obtain ⟨g, hg, hFg⟩ := hF
  exact ⟨g, hg, fun v => by rw [h, hFg]⟩

lemma IsQ.const (c : ℝ) : IsQ (fun _ => c) :=
  ⟨MvPolynomial.C c, by simp, fun v => (fv_C c v).symm⟩

lemma IsQ.add {F G : ℝ² → ℝ} (hF : IsQ F) (hG : IsQ G) : IsQ (fun v => F v + G v) := by
  obtain ⟨f, hf, hFf⟩ := hF
  obtain ⟨g, hg, hGg⟩ := hG
  refine ⟨f + g, le_trans (MvPolynomial.totalDegree_add _ _) (max_le hf hg), fun v => ?_⟩
  beta_reduce; rw [hFf, hGg, fv_add]

lemma IsQ.smul {F : ℝ² → ℝ} (c : ℝ) (hF : IsQ F) : IsQ (fun v => c * F v) := by
  obtain ⟨f, hf, hFf⟩ := hF
  refine ⟨MvPolynomial.C c * f, le_trans (MvPolynomial.totalDegree_mul _ _) (by simpa using hf),
    fun v => ?_⟩
  beta_reduce; rw [hFf, fv_mul, fv_C]

lemma IsQ.sub {F G : ℝ² → ℝ} (hF : IsQ F) (hG : IsQ G) : IsQ (fun v => F v - G v) :=
  (hF.add (hG.smul (-1))).congr (fun v => by ring)

lemma IsAff.isQ {F : ℝ² → ℝ} (hF : IsAff F) : IsQ F := by
  obtain ⟨a, b, c, h⟩ := hF
  exact ⟨affP a b c, le_trans (totalDegree_affP_le a b c) (by norm_num),
    fun v => by rw [h, fv_affP]⟩

lemma IsAff.mul {F G : ℝ² → ℝ} (hF : IsAff F) (hG : IsAff G) : IsQ (fun v => F v * G v) := by
  obtain ⟨a, b, c, hF⟩ := hF
  obtain ⟨a', b', c', hG⟩ := hG
  refine ⟨affP a b c * affP a' b' c', le_trans (MvPolynomial.totalDegree_mul _ _) ?_,
    fun v => ?_⟩
  · have := totalDegree_affP_le a b c
    have := totalDegree_affP_le a' b' c'
    omega
  · beta_reduce; rw [hF, hG, fv_mul, fv_affP, fv_affP]

lemma isQ_fv {g : MvPolynomial (Fin 2) ℝ} (hg : g.totalDegree ≤ 2) : IsQ (fv g) :=
  ⟨g, hg, fun _ => rfl⟩

lemma IsQ.comp {F : ℝ² → ℝ} (hF : IsQ F) {σ : ℝ² → ℝ²} (h0 : IsAff fun v => σ v 0)
    (h1 : IsAff fun v => σ v 1) : IsQ (fun v => F (σ v)) := by
  obtain ⟨g, hg, hFg⟩ := hF
  have hq : IsQ (fun v => c00 g + c10 g * σ v 0 + c01 g * σ v 1 + c20 g * (σ v 0 * σ v 0)
      + c11 g * (σ v 0 * σ v 1) + c02 g * (σ v 1 * σ v 1)) :=
    (((((IsQ.const (c00 g)).add (h0.isQ.smul (c10 g))).add (h1.isQ.smul (c01 g))).add
      ((h0.mul h0).smul (c20 g))).add ((h0.mul h1).smul (c11 g))).add ((h1.mul h1).smul (c02 g))
  exact hq.congr (fun v => by rw [hFg, fv_eq hg]; ring)

lemma isAff_x (a : ℝ) : IsAff (fun v => v 0 - a) := ⟨1, 0, -a, fun v => by ring⟩
lemma isAff_y (a : ℝ) : IsAff (fun v => v 1 - a) := ⟨0, 1, -a, fun v => by ring⟩

lemma isQ_sqd (c : ℝ²) : IsQ (sqd c) :=
  (((isAff_x (c 0)).mul (isAff_x (c 0))).add ((isAff_y (c 1)).mul (isAff_y (c 1)))).congr
    (fun v => rfl)

/-! ## B2: the five-point lemma -/

/-- Rotation of `u` by a right angle. -/
noncomputable def rotq (u : ℝ²) : ℝ² := mk2 (-u 1) (u 0)

/-- The chart `(s, t) ↦ P + s u + t u^⊥`. -/
noncomputable def chart (P u w : ℝ²) : ℝ² := P + w 0 • u + w 1 • rotq u

/-- Inverse of `chart P u` for `u ≠ 0`. -/
noncomputable def chartInv (P u v : ℝ²) : ℝ² :=
  mk2 (((v 0 - P 0) * u 0 + (v 1 - P 1) * u 1) / (u 0 ^ 2 + u 1 ^ 2))
    ((u 0 * (v 1 - P 1) - u 1 * (v 0 - P 0)) / (u 0 ^ 2 + u 1 ^ 2))

lemma normsq_pos {u : ℝ²} (hu : u ≠ 0) : 0 < u 0 ^ 2 + u 1 ^ 2 := by
  by_contra h
  apply hu
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  exact pt_ext (by simp [h0]) (by simp [h1])

lemma chart_apply0 (P u w : ℝ²) : chart P u w 0 = P 0 + w 0 * u 0 - w 1 * u 1 := by
  simp [chart, rotq]; ring

lemma chart_apply1 (P u w : ℝ²) : chart P u w 1 = P 1 + w 0 * u 1 + w 1 * u 0 := by
  simp [chart, rotq]

lemma chart_chartInv {P u : ℝ²} (hu : u ≠ 0) (v : ℝ²) : chart P u (chartInv P u v) = v := by
  have hN := (normsq_pos hu).ne'
  apply pt_ext
  · rw [chart_apply0]; simp only [chartInv, mk2_apply0, mk2_apply1]
    field_simp; ring
  · rw [chart_apply1]; simp only [chartInv, mk2_apply0, mk2_apply1]
    field_simp; ring

lemma chartInv_apply1 (P Q v : ℝ²) :
    chartInv P (Q - P) v 1 = det3 P Q v / ((Q - P) 0 ^ 2 + (Q - P) 1 ^ 2) := by
  simp only [chartInv, mk2_apply1, det3, PiLp.sub_apply]

lemma det3_chartInv {P u : ℝ²} (hu : u ≠ 0) (a b c : ℝ²) :
    det3 (chartInv P u a) (chartInv P u b) (chartInv P u c) * (u 0 ^ 2 + u 1 ^ 2)
      = det3 a b c := by
  have hN := (normsq_pos hu).ne'
  simp only [det3, chartInv, mk2_apply0, mk2_apply1]
  field_simp
  ring

lemma aff_zero_of_three {k0 k1 k2 : ℝ} {w1 w2 w3 : ℝ²} (hnc : det3 w1 w2 w3 ≠ 0)
    (h1 : k0 + k1 * w1 0 + k2 * w1 1 = 0) (h2 : k0 + k1 * w2 0 + k2 * w2 1 = 0)
    (h3 : k0 + k1 * w3 0 + k2 * w3 1 = 0) : k0 = 0 ∧ k1 = 0 ∧ k2 = 0 := by
  have e1 : k1 * det3 w1 w2 w3 = 0 := by
    unfold det3
    linear_combination (w3 1 - w1 1) * (h2 - h1) - (w2 1 - w1 1) * (h3 - h1)
  have e2 : k2 * det3 w1 w2 w3 = 0 := by
    unfold det3
    linear_combination (w2 0 - w1 0) * (h3 - h1) - (w3 0 - w1 0) * (h2 - h1)
  have hk1 := (mul_eq_zero.mp e1).resolve_right hnc
  have hk2 := (mul_eq_zero.mp e2).resolve_right hnc
  refine ⟨?_, hk1, hk2⟩
  rw [hk1, hk2] at h1; linarith

/-- A quadratic function that vanishes at three points of a line and at three non-collinear
points off that line vanishes everywhere. -/
lemma IsQ.eq_zero_of_line {F : ℝ² → ℝ} (hF : IsQ F) {P1 P2 : ℝ²} (h12 : P1 ≠ P2) {r : ℝ}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (h1 : F P1 = 0) (h2 : F P2 = 0) (h3 : F (P1 + r • (P2 - P1)) = 0)
    {w1 w2 w3 : ℝ²} (hw1 : F w1 = 0) (hw2 : F w2 = 0) (hw3 : F w3 = 0)
    (ho1 : det3 P1 P2 w1 ≠ 0) (ho2 : det3 P1 P2 w2 ≠ 0) (ho3 : det3 P1 P2 w3 ≠ 0)
    (hnc : det3 w1 w2 w3 ≠ 0) : ∀ v, F v = 0 := by
  have hu : P2 - P1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have hN := (normsq_pos hu).ne'
  -- vanishing on the line
  have hline : ∀ μ : ℝ, F (P1 + μ • (P2 - P1)) = 0 := by
    obtain ⟨g, hg, hFg⟩ := hF
    have e0 : fv g (P1 + (0 : ℝ) • (P2 - P1)) = 0 := by
      rw [zero_smul, add_zero, ← hFg]; exact h1
    have e1 : fv g (P1 + (1 : ℝ) • (P2 - P1)) = 0 := by
      rw [show P1 + (1 : ℝ) • (P2 - P1) = P2 by simp, ← hFg]; exact h2
    have e2 : fv g (P1 + r • (P2 - P1)) = 0 := by rw [← hFg]; exact h3
    have := line_vanish hg P1 (P2 - P1) zero_ne_one (Ne.symm hr0) (Ne.symm hr1) e0 e1 e2
    intro μ; rw [hFg]; exact this μ
  -- pull back along the chart
  have hG : IsQ (fun w => F (chart P1 (P2 - P1) w)) :=
    hF.comp ⟨(P2 - P1) 0, -(P2 - P1) 1, P1 0, fun w => by beta_reduce; rw [chart_apply0]; ring⟩
      ⟨(P2 - P1) 1, (P2 - P1) 0, P1 1, fun w => by beta_reduce; rw [chart_apply1]; ring⟩
  obtain ⟨g, hg, hGg⟩ := hG
  have hev : ∀ w : ℝ², F (chart P1 (P2 - P1) w) = c00 g + c10 g * w 0 + c01 g * w 1
      + c20 g * w 0 ^ 2 + c11 g * w 0 * w 1 + c02 g * w 1 ^ 2 :=
    fun w => (hGg w).trans (fv_eq hg w)
  have hax : ∀ s : ℝ, F (chart P1 (P2 - P1) (mk2 s 0)) = 0 := fun s => by
    have : chart P1 (P2 - P1) (mk2 s 0) = P1 + s • (P2 - P1) := by simp [chart]
    rw [this]; exact hline s
  have e0 := hax 0
  have e1 := hax 1
  have e2 := hax (-1)
  rw [hev] at e0 e1 e2
  simp only [mk2_apply0, mk2_apply1] at e0 e1 e2
  norm_num at e0 e1 e2
  have k00 : c00 g = 0 := by linarith
  have k10 : c10 g = 0 := by linarith
  have k20 : c20 g = 0 := by linarith
  have key : ∀ w : ℝ², F w = 0 → det3 P1 P2 w ≠ 0 →
      c01 g + c11 g * chartInv P1 (P2 - P1) w 0 + c02 g * chartInv P1 (P2 - P1) w 1 = 0 := by
    intro w hw hdet
    have h := hev (chartInv P1 (P2 - P1) w)
    rw [chart_chartInv hu, hw, k00, k10, k20] at h
    have hy : chartInv P1 (P2 - P1) w 1 ≠ 0 := by
      rw [chartInv_apply1]; exact div_ne_zero hdet hN
    have : chartInv P1 (P2 - P1) w 1 * (c01 g + c11 g * chartInv P1 (P2 - P1) w 0
        + c02 g * chartInv P1 (P2 - P1) w 1) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left hy
  have hnc' : det3 (chartInv P1 (P2 - P1) w1) (chartInv P1 (P2 - P1) w2)
      (chartInv P1 (P2 - P1) w3) ≠ 0 := by
    intro h0
    have := det3_chartInv (P := P1) hu w1 w2 w3
    rw [h0, zero_mul] at this
    exact hnc this.symm
  obtain ⟨z0, z1, z2⟩ := aff_zero_of_three hnc' (key w1 hw1 ho1) (key w2 hw2 ho2)
    (key w3 hw3 ho3)
  intro v
  have := hev (chartInv P1 (P2 - P1) v)
  rw [chart_chartInv hu] at this
  rw [this, k00, k10, k20, z0, z1, z2]; ring

lemma exists_five {α : Type*} [DecidableEq α] {T : Finset α} (hT : 5 ≤ T.card) :
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T, ∃ e ∈ T, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧
      b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have h1 : 4 ≤ (T.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase a).card)
  have h2 : 3 ≤ ((T.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase a).erase b).card)
  have h3 : 2 ≤ (((T.erase a).erase b).erase c).card := by
    rw [Finset.card_erase_of_mem hc]; omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((T.erase a).erase b).erase c).card)
  have h4 : 1 ≤ ((((T.erase a).erase b).erase c).erase d).card := by
    rw [Finset.card_erase_of_mem hd]; omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp
    (by omega : 0 < ((((T.erase a).erase b).erase c).erase d).card)
  simp only [Finset.mem_erase] at hb hc hd he
  exact ⟨a, ha, b, hb.2, c, hc.2.2, d, hd.2.2.2, e, he.2.2.2.2, Ne.symm hb.1, Ne.symm hc.2.1,
    Ne.symm hd.2.2.1, Ne.symm he.2.2.2.1, Ne.symm hc.1, Ne.symm hd.2.1, Ne.symm he.2.2.1,
    Ne.symm hd.1, Ne.symm he.2.1, Ne.symm he.1⟩

/-- **B2**, function form: a quadratic function vanishing at five points of the conic is a
multiple of `f`. -/
lemma Conic.exists_eq_mul_of_five {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {F : ℝ² → ℝ}
    (hF : IsQ F) {T : Finset ℝ²} (hT : 5 ≤ T.card) (hTZ : (T : Set ℝ²) ⊆ polyZeroSet f)
    (hFT : ∀ z ∈ T, F z = 0) : ∃ l : ℝ, ∀ v, F v = l * fv f v := by
  classical
  obtain ⟨z1, h1, z2, h2, z3, h3, z4, h4, z5, h5, d12, d13, d14, d15, d23, d24, d25, d34, d35,
    d45⟩ := exists_five hT
  have hZ : ∀ z ∈ T, fv f z = 0 := fun z hz => hTZ hz
  have hwf : fv f (z1 + (2 : ℝ) • (z2 - z1)) ≠ 0 := by
    intro hw0
    have hdet : det3 z1 z2 (z1 + (2 : ℝ) • (z2 - z1)) = 0 := by
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have hw1 : z1 ≠ z1 + (2 : ℝ) • (z2 - z1) := by
      intro h; apply d12
      rw [pt_eq_iff] at h ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h
      constructor <;> linarith [h.1, h.2]
    have hw2 : z2 ≠ z1 + (2 : ℝ) • (z2 - z1) := by
      intro h; apply d12
      rw [pt_eq_iff] at h ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h
      constructor <;> linarith [h.1, h.2]
    exact hf.det3_ne_zero (hTZ h1) (hTZ h2) hw0 d12 hw1 hw2 hdet
  set l := F (z1 + (2 : ℝ) • (z2 - z1)) / fv f (z1 + (2 : ℝ) • (z2 - z1)) with hl
  refine ⟨l, ?_⟩
  have hH : IsQ (fun v => F v - l * fv f v) := hF.sub ((isQ_fv hf.deg).smul l)
  have hzero := hH.eq_zero_of_line d12 (r := 2) two_ne_zero (by norm_num)
    (by simp [hFT z1 h1, hZ z1 h1]) (by simp [hFT z2 h2, hZ z2 h2])
    (by simp only [hl]; rw [div_mul_cancel₀ _ hwf, sub_self])
    (w1 := z3) (w2 := z4) (w3 := z5) (by simp [hFT z3 h3, hZ z3 h3])
    (by simp [hFT z4 h4, hZ z4 h4]) (by simp [hFT z5 h5, hZ z5 h5])
    (hf.det3_ne_zero (hTZ h1) (hTZ h2) (hTZ h3) d12 d13 d23)
    (hf.det3_ne_zero (hTZ h1) (hTZ h2) (hTZ h4) d12 d14 d24)
    (hf.det3_ne_zero (hTZ h1) (hTZ h2) (hTZ h5) d12 d15 d25)
    (hf.det3_ne_zero (hTZ h3) (hTZ h4) (hTZ h5) d34 d35 d45)
  intro v
  have := hzero v
  linarith

/-- **B2.** -/
lemma Conic.eq_smul_of_five {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f)
    {g : MvPolynomial (Fin 2) ℝ} (hg : g.totalDegree ≤ 2)
    {T : Finset ℝ²} (hT : 5 ≤ T.card) (hTZ : (T : Set ℝ²) ⊆ polyZeroSet f)
    (hgT : ∀ z ∈ T, MvPolynomial.eval (fun i => z i) g = 0) :
    ∃ l : ℝ, g = MvPolynomial.C l * f := by
  obtain ⟨l, hl⟩ := hf.exists_eq_mul_of_five (isQ_fv hg) hT hTZ hgT
  refine ⟨l, MvPolynomial.funext fun x => ?_⟩
  have := hl (WithLp.toLp 2 x)
  simp only [fv] at this
  simpa using this

/-- **B2**, vanishing form. -/
lemma Conic.vanish_of_five {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f)
    {g : MvPolynomial (Fin 2) ℝ} (hg : g.totalDegree ≤ 2)
    {T : Finset ℝ²} (hT : 5 ≤ T.card) (hTZ : (T : Set ℝ²) ⊆ polyZeroSet f)
    (hgT : ∀ z ∈ T, MvPolynomial.eval (fun i => z i) g = 0) :
    ∀ z ∈ polyZeroSet f, MvPolynomial.eval (fun i => z i) g = 0 := by
  obtain ⟨l, rfl⟩ := hf.eq_smul_of_five hg hT hTZ hgT
  intro z hz
  have hz' : MvPolynomial.eval (fun i => z i) f = 0 := hz
  simp [hz']

/-- **B2**, vanishing form for quadratic functions. -/
lemma Conic.vanish_of_five' {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {F : ℝ² → ℝ}
    (hF : IsQ F) {T : Finset ℝ²} (hT : 5 ≤ T.card) (hTZ : (T : Set ℝ²) ⊆ polyZeroSet f)
    (hFT : ∀ z ∈ T, F z = 0) : ∀ z ∈ polyZeroSet f, F z = 0 := by
  obtain ⟨l, hl⟩ := hf.exists_eq_mul_of_five hF hT hTZ hFT
  intro z hz
  rw [hl, show fv f z = 0 from hz, mul_zero]

/-! ## B3: circles and affine maps -/

/-- **B3.** A circle meets the conic in at most four points. -/
lemma Conic.sphere_card_le_four {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) (c : ℝ²) (ρ : ℝ)
    {T : Finset ℝ²} (hT : (T : Set ℝ²) ⊆ polyZeroSet f ∩ Metric.sphere c ρ) : T.card ≤ 4 := by
  classical
  by_contra hcon
  have h5 : 5 ≤ T.card := by omega
  have hTZ : (T : Set ℝ²) ⊆ polyZeroSet f := fun z hz => (hT hz).1
  have hTS : ∀ z ∈ T, dist z c = ρ := fun z hz => (hT hz).2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hρ : 0 < ρ := by
    by_contra hρ
    have ha' : a = c := dist_le_zero.mp (by linarith [hTS a ha])
    have hb' : b = c := dist_le_zero.mp (by linarith [hTS b hb])
    exact hab (ha'.trans hb'.symm)
  have hF : IsQ (fun v => sqd c v - ρ ^ 2) := (isQ_sqd c).sub (IsQ.const _)
  have hFT : ∀ z ∈ T, sqd c z - ρ ^ 2 = 0 := fun z hz => by rw [sqd_eq, hTS z hz]; ring
  obtain ⟨l, hl⟩ := hf.exists_eq_mul_of_five hF h5 hTZ hFT
  have hl0 : l ≠ 0 := by
    rintro rfl
    have := hl c
    rw [sqd_eq, dist_self, zero_mul] at this
    nlinarith
  apply hf.noCircle
  refine ⟨c, ρ, hρ, fun v hv => ?_⟩
  have hv' : dist v c = ρ := hv
  have := hl v
  rw [sqd_eq, hv', sub_self] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hl0

/-- **B3**, coordinate form: a map with affine coordinates that sends five points of the conic
into the conic maps the conic into itself. -/
lemma Conic.mapsTo_of_five' {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {σ : ℝ² → ℝ²}
    (h0 : IsAff fun v => σ v 0) (h1 : IsAff fun v => σ v 1) {T : Finset ℝ²} (hT : 5 ≤ T.card)
    (hTZ : (T : Set ℝ²) ⊆ polyZeroSet f) (hσ : ∀ z ∈ T, σ z ∈ polyZeroSet f) :
    Set.MapsTo σ (polyZeroSet f) (polyZeroSet f) :=
  fun z hz => hf.vanish_of_five' ((isQ_fv hf.deg).comp h0 h1) hT hTZ hσ z hz

lemma isAff_affineMap (τ : ℝ² →ᵃ[ℝ] ℝ²) (i : Fin 2) : IsAff (fun v => τ v i) := by
  refine ⟨τ.linear (mk2 1 0) i, τ.linear (mk2 0 1) i, τ 0 i, fun v => ?_⟩
  have hv : v = v 0 • mk2 1 0 + v 1 • mk2 0 1 := by
    apply pt_ext <;> simp
  have hτ : τ v = τ.linear v + τ 0 := by
    have := τ.linearMap_vsub v 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at this
    rw [this]; abel
  beta_reduce
  rw [hτ]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **B3.** -/
lemma Conic.mapsTo_of_five {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) (τ : ℝ² →ᵃ[ℝ] ℝ²)
    {T : Finset ℝ²} (hT : 5 ≤ T.card) (hTZ : (T : Set ℝ²) ⊆ polyZeroSet f)
    (hτ : ∀ z ∈ T, τ z ∈ polyZeroSet f) : Set.MapsTo τ (polyZeroSet f) (polyZeroSet f) :=
  hf.mapsTo_of_five' (isAff_affineMap τ 0) (isAff_affineMap τ 1) hT hTZ hτ

/-! ## Affine maps from coordinates -/

/-- The linear map with matrix `[[a, b], [c, d]]`. -/
noncomputable def mkLin (a b c d : ℝ) : ℝ² →ₗ[ℝ] ℝ² where
  toFun v := mk2 (a * v 0 + b * v 1) (c * v 0 + d * v 1)
  map_add' v w := by apply pt_ext <;> simp <;> ring
  map_smul' r v := by apply pt_ext <;> simp <;> ring

/-- The affine map `v ↦ (a v₀ + b v₁ + t₀, c v₀ + d v₁ + t₁)`. -/
noncomputable def mkAff (a b t0 c d t1 : ℝ) : ℝ² →ᵃ[ℝ] ℝ² :=
  (mkLin a b c d).toAffineMap + AffineMap.const ℝ ℝ² (mk2 t0 t1)

lemma mkAff_apply0 (a b t0 c d t1 : ℝ) (v : ℝ²) :
    mkAff a b t0 c d t1 v 0 = a * v 0 + b * v 1 + t0 := by
  simp [mkAff, mkLin]

lemma mkAff_apply1 (a b t0 c d t1 : ℝ) (v : ℝ²) :
    mkAff a b t0 c d t1 v 1 = c * v 0 + d * v 1 + t1 := by
  simp [mkAff, mkLin]

end Erdos655.PdZ2
