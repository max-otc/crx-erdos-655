module

public import Erdos655.Defs

@[expose] public section

open Filter Finset EuclideanGeometry

namespace Erdos655

/-- Isometric identification `ℝ² → ℂ`. -/
noncomputable def e2c (p : ℝ²) : ℂ := ⟨p 0, p 1⟩

/-- Inverse identification `ℂ → ℝ²`. -/
noncomputable def c2e (z : ℂ) : ℝ² := WithLp.toLp 2 ![z.re, z.im]

@[simp] lemma e2c_c2e (z : ℂ) : e2c (c2e z) = z := by
  apply Complex.ext <;> simp [e2c, c2e]

@[simp] lemma c2e_e2c (p : ℝ²) : c2e (e2c p) = p := by
  ext i
  fin_cases i <;> simp [e2c, c2e]

lemma e2c_add (p q : ℝ²) : e2c (p + q) = e2c p + e2c q := by
  apply Complex.ext <;> simp [e2c]

lemma e2c_sub (p q : ℝ²) : e2c (p - q) = e2c p - e2c q := by
  apply Complex.ext <;> simp [e2c]

lemma e2c_smul (r : ℝ) (p : ℝ²) : e2c (r • p) = (r : ℂ) * e2c p := by
  apply Complex.ext <;> simp [e2c]

lemma e2c_zero : e2c (0 : ℝ²) = 0 := by
  apply Complex.ext <;> simp [e2c]

lemma c2e_add (z w : ℂ) : c2e (z + w) = c2e z + c2e w := by
  ext i; fin_cases i <;> simp [c2e]

lemma c2e_sub (z w : ℂ) : c2e (z - w) = c2e z - c2e w := by
  ext i; fin_cases i <;> simp [c2e]

lemma c2e_smul (r : ℝ) (z : ℂ) : c2e ((r : ℂ) * z) = r • c2e z := by
  ext i; fin_cases i <;> simp [c2e]

lemma c2e_zero : c2e 0 = (0 : ℝ²) := by
  ext i; fin_cases i <;> simp [c2e]

lemma e2c_injective : Function.Injective e2c :=
  Function.LeftInverse.injective c2e_e2c

lemma c2e_injective : Function.Injective c2e :=
  Function.LeftInverse.injective e2c_c2e

lemma norm_e2c (p : ℝ²) : ‖e2c p‖ = ‖p‖ := by
  have h1 : ‖e2c p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [e2c, sq]
  have h2 : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (e2c p), norm_nonneg p]

lemma norm_c2e (z : ℂ) : ‖c2e z‖ = ‖z‖ := by
  simpa using (norm_e2c (c2e z)).symm

lemma dist_e2c (p q : ℝ²) : dist (e2c p) (e2c q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ← e2c_sub, norm_e2c]

lemma dist_c2e (z w : ℂ) : dist (c2e z) (c2e w) = dist z w := by
  simpa using (dist_e2c (c2e z) (c2e w)).symm

/-- Real-linear isometric equivalence `ℝ² ≃ₗᵢ[ℝ] ℂ`. -/
noncomputable def e2cLIE : ℝ² ≃ₗᵢ[ℝ] ℂ where
  toFun := e2c
  invFun := c2e
  left_inv := c2e_e2c
  right_inv := e2c_c2e
  map_add' := e2c_add
  map_smul' := fun r p => by simp [e2c_smul, Complex.real_smul]
  norm_map' := norm_e2c

/-- Direct isometries of `ℝ²` (`z ↦ u * z + t` with `‖u‖ = 1`). -/
@[ext]
structure DirectIsom where
  rot : ℂ
  hrot : ‖rot‖ = 1
  trans : ℂ

namespace DirectIsom

noncomputable def apply (g : DirectIsom) (p : ℝ²) : ℝ² :=
  c2e (g.rot * e2c p + g.trans)

noncomputable def one : DirectIsom := ⟨1, by simp, 0⟩

noncomputable def mul (g h : DirectIsom) : DirectIsom where
  rot := g.rot * h.rot
  hrot := by simp [g.hrot, h.hrot]
  trans := g.rot * h.trans + g.trans

noncomputable def inv (g : DirectIsom) : DirectIsom where
  rot := g.rot⁻¹
  hrot := by simp [g.hrot]
  trans := -(g.rot⁻¹ * g.trans)

lemma apply_one (p : ℝ²) : one.apply p = p := by
  simp [one, apply]

lemma apply_mul (g h : DirectIsom) (p : ℝ²) : (g.mul h).apply p = g.apply (h.apply p) := by
  simp [mul, apply]; ring_nf

lemma rot_ne_zero (g : DirectIsom) : g.rot ≠ 0 := by
  intro h; have := g.hrot; simp [h] at this

lemma apply_inv_left (g : DirectIsom) (p : ℝ²) : g.inv.apply (g.apply p) = p := by
  have hr := g.rot_ne_zero
  simp only [inv, apply, e2c_c2e]
  have : g.rot⁻¹ * (g.rot * e2c p + g.trans) + -(g.rot⁻¹ * g.trans) = e2c p := by
    field_simp [hr]; ring
  rw [this, c2e_e2c]

lemma apply_inv_right (g : DirectIsom) (p : ℝ²) : g.apply (g.inv.apply p) = p := by
  have hr := g.rot_ne_zero
  simp only [inv, apply, e2c_c2e]
  have : g.rot * (g.rot⁻¹ * e2c p + -(g.rot⁻¹ * g.trans)) + g.trans = e2c p := by
    field_simp [hr]; ring
  rw [this, c2e_e2c]

lemma apply_injective (g : DirectIsom) : Function.Injective g.apply :=
  Function.LeftInverse.injective g.apply_inv_left

lemma apply_bijective (g : DirectIsom) : Function.Bijective g.apply :=
  ⟨g.apply_injective, Function.RightInverse.surjective g.apply_inv_right⟩

lemma dist_apply (g : DirectIsom) (p q : ℝ²) : dist (g.apply p) (g.apply q) = dist p q := by
  rw [apply, apply, dist_c2e, dist_eq_norm, ← dist_e2c, dist_eq_norm]
  have : g.rot * e2c p + g.trans - (g.rot * e2c q + g.trans) = g.rot * (e2c p - e2c q) := by ring
  rw [this, norm_mul, g.hrot, one_mul]

lemma ext_of_apply_eq {g h : DirectIsom} (heq : ∀ p, g.apply p = h.apply p) : g = h := by
  have h0 : g.trans = h.trans := by
    have := congrArg e2c (heq 0)
    simpa [apply, e2c_zero] using this
  have h1 : g.rot = h.rot := by
    have := congrArg e2c (heq (c2e 1))
    simp [apply, h0] at this
    exact this
  exact DirectIsom.ext h1 h0

/-- Number of points `p ∈ X` mapped into `X` by `g`. -/
noncomputable def matchesCount (g : DirectIsom) (X : Finset ℝ²) : ℕ := by
  classical exact (X.filter fun p => g.apply p ∈ X).card

end DirectIsom

/-- Indirect isometries of `ℝ²` (`z ↦ u * conj z + t` with `‖u‖ = 1`). -/
@[ext]
structure IndirectIsom where
  rot : ℂ
  hrot : ‖rot‖ = 1
  trans : ℂ

namespace IndirectIsom

noncomputable def apply (h : IndirectIsom) (p : ℝ²) : ℝ² :=
  c2e (h.rot * starRingEnd ℂ (e2c p) + h.trans)

/-- Reflection across the x-axis: `(x, y) ↦ (x, -y)`. -/
noncomputable def reflectX : IndirectIsom := ⟨1, by simp, 0⟩

/-- Composing `reflectX` after an indirect isometry yields a direct isometry. -/
noncomputable def toDirectViaReflectX (h : IndirectIsom) : DirectIsom where
  rot := starRingEnd ℂ h.rot
  hrot := by simp [h.hrot]
  trans := starRingEnd ℂ h.trans

lemma apply_toDirectViaReflectX (h : IndirectIsom) (p : ℝ²) :
    h.toDirectViaReflectX.apply p = reflectX.apply (h.apply p) := by
  simp [toDirectViaReflectX, reflectX, DirectIsom.apply, apply]

lemma toDirectViaReflectX_injective : Function.Injective toDirectViaReflectX := by
  intro h₁ h₂ heq
  have hrot : starRingEnd ℂ h₁.rot = starRingEnd ℂ h₂.rot := congrArg DirectIsom.rot heq
  have htr : starRingEnd ℂ h₁.trans = starRingEnd ℂ h₂.trans := congrArg DirectIsom.trans heq
  exact IndirectIsom.ext (starRingEnd ℂ |>.injective hrot) (starRingEnd ℂ |>.injective htr)

lemma reflectX_apply_self (p : ℝ²) : reflectX.apply (reflectX.apply p) = p := by
  simp [reflectX, apply]

lemma reflectX_dist (p q : ℝ²) : dist (reflectX.apply p) (reflectX.apply q) = dist p q := by
  rw [reflectX, apply, apply, dist_c2e, dist_eq_norm, ← dist_e2c, dist_eq_norm]
  simp only [one_mul, add_zero, ← map_sub, Complex.norm_conj]

end IndirectIsom

/-- Orientation-preserving similarities of `ℝ²` (`z ↦ s * u * z + t` with `s > 0`, `‖u‖ = 1`). -/
structure Similarity where
  scale : ℝ
  hscale : 0 < scale
  rot : ℂ
  hrot : ‖rot‖ = 1
  trans : ℂ

namespace Similarity

noncomputable def apply (s : Similarity) (p : ℝ²) : ℝ² :=
  c2e ((s.scale : ℂ) * s.rot * e2c p + s.trans)

noncomputable def inv (s : Similarity) : Similarity where
  scale := s.scale⁻¹
  hscale := inv_pos.mpr s.hscale
  rot := s.rot⁻¹
  hrot := by simp [s.hrot]
  trans := -((s.scale⁻¹ : ℂ) * s.rot⁻¹ * s.trans)

lemma rot_ne_zero (s : Similarity) : s.rot ≠ 0 := by
  intro h; have := s.hrot; simp [h] at this

lemma apply_inv_left (s : Similarity) (p : ℝ²) : s.inv.apply (s.apply p) = p := by
  have hs : (s.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt s.hscale)
  have hr := s.rot_ne_zero
  simp only [inv, apply, e2c_c2e, Complex.ofReal_inv]
  have : (s.scale : ℂ)⁻¹ * s.rot⁻¹ * ((s.scale : ℂ) * s.rot * e2c p + s.trans) +
      -((s.scale : ℂ)⁻¹ * s.rot⁻¹ * s.trans) = e2c p := by
    field_simp [hs, hr]; ring
  rw [this, c2e_e2c]

lemma apply_inv_right (s : Similarity) (p : ℝ²) : s.apply (s.inv.apply p) = p := by
  have hs : (s.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt s.hscale)
  have hr := s.rot_ne_zero
  simp only [inv, apply, e2c_c2e, Complex.ofReal_inv]
  have : (s.scale : ℂ) * s.rot * ((s.scale : ℂ)⁻¹ * s.rot⁻¹ * e2c p +
      -((s.scale : ℂ)⁻¹ * s.rot⁻¹ * s.trans)) + s.trans = e2c p := by
    field_simp [hs, hr]; ring
  rw [this, c2e_e2c]

lemma apply_injective (s : Similarity) : Function.Injective s.apply :=
  Function.LeftInverse.injective s.apply_inv_left

lemma apply_bijective (s : Similarity) : Function.Bijective s.apply :=
  ⟨s.apply_injective, Function.RightInverse.surjective s.apply_inv_right⟩

lemma dist_apply (s : Similarity) (p q : ℝ²) :
    dist (s.apply p) (s.apply q) = s.scale * dist p q := by
  rw [apply, apply, dist_c2e, dist_eq_norm, ← dist_e2c, dist_eq_norm]
  have : (s.scale : ℂ) * s.rot * e2c p + s.trans - ((s.scale : ℂ) * s.rot * e2c q + s.trans) =
      (s.scale : ℂ) * s.rot * (e2c p - e2c q) := by ring
  rw [this, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt s.hscale),
    s.hrot, mul_one]

/-- As an affine equivalence on `ℝ²`. -/
noncomputable def toAffineEquiv (s : Similarity) : ℝ² ≃ᵃ[ℝ] ℝ² where
  toFun := s.apply
  invFun := s.inv.apply
  left_inv := s.apply_inv_left
  right_inv := s.apply_inv_right
  linear :=
    { toFun := fun p => c2e ((s.scale : ℂ) * s.rot * e2c p)
      invFun := fun p => c2e ((s.scale : ℂ)⁻¹ * s.rot⁻¹ * e2c p)
      left_inv := fun p => by
        have hs : (s.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt s.hscale)
        have hr := s.rot_ne_zero
        simp only [e2c_c2e]
        have : (s.scale : ℂ)⁻¹ * s.rot⁻¹ * ((s.scale : ℂ) * s.rot * e2c p) = e2c p := by
          field_simp [hs, hr]
        rw [this, c2e_e2c]
      right_inv := fun p => by
        have hs : (s.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt s.hscale)
        have hr := s.rot_ne_zero
        simp only [e2c_c2e]
        have : (s.scale : ℂ) * s.rot * ((s.scale : ℂ)⁻¹ * s.rot⁻¹ * e2c p) = e2c p := by
          field_simp [hs, hr]
        rw [this, c2e_e2c]
      map_add' := fun p q => by
        simp only [e2c_add, mul_add, c2e_add]
      map_smul' := fun r p => by
        simp only [e2c_smul, RingHom.id_apply]
        rw [← c2e_smul]
        congr 1; ring }
  map_vadd' := fun p v => by
    apply e2c_injective
    change e2c (s.apply (v + p)) = e2c (c2e ((s.scale : ℂ) * s.rot * e2c v) + s.apply p)
    simp only [apply, e2c_add, e2c_c2e]
    ring

end Similarity

/-- Count of points of `X` at exact distance `r` from `x`: `a_x(r)`. -/
noncomputable def sphereCount (X : Finset ℝ²) (x : ℝ²) (r : ℝ) : ℕ := by
  classical exact (X.filter fun y => dist x y = r).card

/-- Count of points of `X` in the closed disk `B(p, r)`. -/
noncomputable def closedDiskCount (X : Finset ℝ²) (p : ℝ²) (r : ℝ) : ℕ := by
  classical exact (X.filter fun y => dist y p ≤ r).card

/-- Centroid `b = (1/|X|) ∑_{x ∈ X} x`. -/
noncomputable def centroid (X : Finset ℝ²) : ℝ² :=
  ((X.card : ℝ)⁻¹) • ∑ x ∈ X, x

/-- Regular `n`-gon vertices with center `b`, circumradius `R`, phase `θ₀`. -/
noncomputable def regPolygonVerts (b : ℝ²) (R θ₀ : ℝ) (n : ℕ) (j : Fin n) : ℝ² :=
  b + R • c2e (Complex.exp (↑(θ₀ + 2 * Real.pi * (j : ℝ) / (n : ℝ)) * Complex.I))

/-- Standard unit regular `n`-gon `V_n`. -/
noncomputable def unitPolygonVert (n : ℕ) (j : Fin n) : ℝ² :=
  regPolygonVerts 0 1 0 n j

/-- Distance energy `E(X) = |{((p₁,p₂),(q₁,q₂)) : p₁≠p₂, q₁≠q₂, |p₁-p₂| = |q₁-q₂|}|`. -/
noncomputable def distEnergy (X : Finset ℝ²) : ℕ := by
  classical
  exact ((X.offDiag ×ˢ X.offDiag).filter fun pq => dist pq.1.1 pq.1.2 = dist pq.2.1 pq.2.2).card

/-- Zero set of a real 2-variable polynomial in `ℝ²`. -/
def polyZeroSet (f : MvPolynomial (Fin 2) ℝ) : Set ℝ² :=
  {p : ℝ² | MvPolynomial.eval (fun i => p i) f = 0}

/-- A set in `ℝ²` contains a line. -/
def containsLine (S : Set ℝ²) : Prop :=
  ∃ L : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction = 1 ∧ (L : Set ℝ²) ⊆ S

/-- A set in `ℝ²` contains a positive-radius circle. -/
def containsCircle (S : Set ℝ²) : Prop :=
  ∃ (c : ℝ²) (r : ℝ), 0 < r ∧ Metric.sphere c r ⊆ S

/-- Maximum number of points of `X` on the zero set of a nonzero polynomial of degree `≤ 2`. -/
noncomputable def maxOnConic (X : Finset ℝ²) : ℕ := by
  classical
  exact sSup {m : ℕ | ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ 2 ∧
    (X.filter fun p => p ∈ polyZeroSet f).card = m}

/-- A line in `ℝ³ = Fin 3 → ℝ`. -/
def IsLine3D (L : AffineSubspace ℝ (Fin 3 → ℝ)) : Prop :=
  Module.finrank ℝ L.direction = 1

/-- A plane in `ℝ³ = Fin 3 → ℝ`. -/
def IsPlane3D (Pl : AffineSubspace ℝ (Fin 3 → ℝ)) : Prop :=
  Module.finrank ℝ Pl.direction = 2

/-- A regulus (doubly ruled quadric surface: hyperboloid of one sheet or hyperbolic paraboloid)
in `ℝ³`, characterised projectively as a `GL(4, ℝ)` image of `{v₀ v₃ = v₁ v₂}`. -/
def IsRegulus (R : Set (Fin 3 → ℝ)) : Prop :=
  ∃ M : Matrix.GeneralLinearGroup (Fin 4) ℝ,
    R = {p : Fin 3 → ℝ |
      let v := M.val.mulVec ![p 0, p 1, p 2, 1]
      v 0 * v 3 = v 1 * v 2}

/-! ### Equivalence of `IsValid` with `sphereCount ≤ 2` -/

lemma isValid_iff_sphereCount_le_two (X : Finset ℝ²) :
    IsValid X ↔ ∀ x ∈ X, ∀ r > 0, sphereCount X x r ≤ 2 := by
  classical
  have hEq : ∀ (x : ℝ²) (r : ℝ),
      (Metric.sphere x r ∩ (X : Set ℝ²)) = ((X.filter fun y => dist x y = r) : Set ℝ²) := by
    intro x r
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_sphere, Finset.mem_coe, Finset.mem_filter]
    rw [dist_comm, and_comm]
  constructor
  · intro h x hx r hr
    have hlt : (Metric.sphere x r ∩ (X : Set ℝ²)).ncard < 3 := not_le.mp (h x hx r hr)
    rw [hEq, Set.ncard_coe_finset] at hlt
    exact Nat.lt_succ_iff.mp hlt
  · intro h x hx r hr
    have hle := h x hx r hr
    rw [hEq, Set.ncard_coe_finset]
    exact not_le.mpr (Nat.lt_succ_of_le hle)

/-! ### General-position bounds on lines and circles -/

lemma card_on_line_le_two {X : Finset ℝ²} (hNT : NonTrilinear (X : Set ℝ²))
    (L : AffineSubspace ℝ ℝ²) (hL : Module.finrank ℝ L.direction = 1) :
    (by classical exact (X.filter fun p => p ∈ L).card) ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  have h3 : 3 ≤ (X.filter fun p => p ∈ L).card := hgt
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
  rw [Finset.card_eq_three] at hs_card
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs_card
  have ha : a ∈ X ∧ a ∈ L := Finset.mem_filter.mp (hs_sub (by simp))
  have hb : b ∈ X ∧ b ∈ L := Finset.mem_filter.mp (hs_sub (by simp))
  have hc : c ∈ X ∧ c ∈ L := Finset.mem_filter.mp (hs_sub (by simp))
  have hnotcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := hNT ha.1 hb.1 hc.1 hab hbc hac
  apply hnotcol
  rw [collinear_iff_of_mem (Set.mem_insert a _)]
  have hdir : (L.direction : Submodule ℝ ℝ²) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hL; omega
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir
  refine ⟨v, fun x hx => ?_⟩
  have hxL : x ∈ L := by
    rcases hx with rfl | rfl | rfl
    · exact ha.2
    · exact hb.2
    · exact hc.2
  have hsub : x -ᵥ a ∈ L.direction := AffineSubspace.vsub_mem_direction hxL ha.2
  have hspan : Submodule.span ℝ {v} = L.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)
    · rw [finrank_span_singleton hv0, hL]
  rw [← hspan, Submodule.mem_span_singleton] at hsub
  obtain ⟨r, hr⟩ := hsub
  exact ⟨r, by rw [hr, vsub_vadd]⟩

lemma card_on_circle_le_three {X : Finset ℝ²} (hNC : NoFourConcyclic (X : Set ℝ²))
    (c : ℝ²) (r : ℝ) :
    (by classical exact (X.filter fun p => dist p c = r).card) ≤ 3 := by
  classical
  by_contra hgt
  push Not at hgt
  have h4 : 4 ≤ (X.filter fun p => dist p c = r).card := hgt
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h4
  have hsX : (s : Set ℝ²) ⊆ (X : Set ℝ²) := fun p hp => (Finset.mem_filter.mp (hs_sub hp)).1
  have hncard : (s : Set ℝ²).ncard = 4 := by rw [Set.ncard_coe_finset, hs_card]
  have hcosph : Cospherical (s : Set ℝ²) := ⟨c, r, fun p hp => (Finset.mem_filter.mp (hs_sub hp)).2⟩
  exact hNC (s : Set ℝ²) hsX hncard hcosph

/-! ### Similarity invariance -/

lemma Similarity.image_card (s : Similarity) (X : Finset ℝ²) :
    (X.image s.apply).card = X.card :=
  Finset.card_image_of_injective X s.apply_injective

lemma Similarity.isValid_image (s : Similarity) {X : Finset ℝ²} (hV : IsValid X) :
    IsValid (X.image s.apply) := by
  classical
  rw [isValid_iff_sphereCount_le_two] at hV ⊢
  intro y hy r hr
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hcard : sphereCount (X.image s.apply) (s.apply x) r = sphereCount X x (r / s.scale) := by
    unfold sphereCount
    have hEq : (X.image s.apply).filter (fun z => dist (s.apply x) z = r) =
        (X.filter (fun z => dist x z = r / s.scale)).image s.apply := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hd⟩
        refine ⟨w, ⟨hw, ?_⟩, rfl⟩
        rw [s.dist_apply] at hd
        exact (eq_div_iff (ne_of_gt s.hscale)).mpr (by linarith)
      · rintro ⟨w, ⟨hw, hd⟩, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, ?_⟩
        rw [s.dist_apply, hd]
        exact mul_div_cancel₀ r (ne_of_gt s.hscale)
    rw [hEq, Finset.card_image_of_injective _ s.apply_injective]
  rw [hcard]
  exact hV x hx (r / s.scale) (div_pos hr s.hscale)

lemma Similarity.inGeneralPosition_image (s : Similarity) {X : Finset ℝ²}
    (hG : InGeneralPosition (X : Set ℝ²)) :
    InGeneralPosition ((X.image s.apply : Finset ℝ²) : Set ℝ²) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy z hz hxy hyz hxz hcol
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy hz
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    have hxy0 : x₀ ≠ y₀ := fun h => hxy (congrArg s.apply h)
    have hyz0 : y₀ ≠ z₀ := fun h => hyz (congrArg s.apply h)
    have hxz0 : x₀ ≠ z₀ := fun h => hxz (congrArg s.apply h)
    apply hG.1 hx₀ hy₀ hz₀ hxy0 hyz0 hxz0
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
    obtain ⟨p₀, v, hv⟩ := hcol
    refine ⟨s.inv.apply p₀, s.toAffineEquiv.symm.linear v, fun p hp => ?_⟩
    have hsp : s.apply p ∈ ({s.apply x₀, s.apply y₀, s.apply z₀} : Set ℝ²) := by
      rcases hp with rfl | rfl | rfl <;> simp
    obtain ⟨r, hr⟩ := hv (s.apply p) hsp
    refine ⟨r, ?_⟩
    have h1 := congrArg s.toAffineEquiv.symm hr
    have h2 : s.toAffineEquiv.symm (s.apply p) = p := s.apply_inv_left p
    rw [h2, AffineEquiv.map_vadd, map_smul] at h1
    exact h1
  · intro T hT hT4 hcosph
    obtain ⟨c, r, hr⟩ := hcosph
    let T₀ : Set ℝ² := s.inv.apply '' T
    have hT₀sub : T₀ ⊆ (X : Set ℝ²) := by
      rintro _ ⟨p, hp, rfl⟩
      have hp' := hT hp
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp'
      obtain ⟨x, hx, rfl⟩ := hp'
      rwa [s.apply_inv_left]
    have hT₀4 : T₀.ncard = 4 := by
      rw [Set.ncard_image_of_injective _ s.inv.apply_injective, hT4]
    have hcosph₀ : Cospherical T₀ := by
      refine ⟨s.inv.apply c, s.scale⁻¹ * r, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      rw [s.inv.dist_apply, hr p hp]
      rfl
    exact hG.2 T₀ hT₀sub hT₀4 hcosph₀

lemma Similarity.distinctDistances_image (s : Similarity) (X : Finset ℝ²) :
    distinctDistances (X.image s.apply) = distinctDistances X := by
  classical
  unfold distinctDistances distanceSet
  have hEq : ((X.image s.apply).offDiag.image fun pair => dist pair.1 pair.2) =
      (X.offDiag.image fun pair => dist pair.1 pair.2).image (fun r => s.scale * r) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists]
    constructor
    · rintro ⟨p, q, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne⟩, rfl⟩
      exact ⟨dist x y, ⟨x, y, ⟨hx, hy, fun h => hne (congrArg s.apply h)⟩, rfl⟩,
        (s.dist_apply x y).symm⟩
    · rintro ⟨r, ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩, rfl⟩
      exact ⟨s.apply x, s.apply y,
        ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h => hne (s.apply_injective h)⟩,
        s.dist_apply x y⟩
  rw [hEq]
  exact Finset.card_image_of_injective _ (mul_right_injective₀ (ne_of_gt s.hscale))

lemma Similarity.distEnergy_image (s : Similarity) (X : Finset ℝ²) :
    distEnergy (X.image s.apply) = distEnergy X := by
  classical
  unfold distEnergy
  let f : (ℝ² × ℝ²) × (ℝ² × ℝ²) → (ℝ² × ℝ²) × (ℝ² × ℝ²) :=
    fun pq => ((s.apply pq.1.1, s.apply pq.1.2), (s.apply pq.2.1, s.apply pq.2.2))
  have hf_inj : Function.Injective f := by
    intro a b h
    have h1 := congrArg (fun z => z.1.1) h
    have h2 := congrArg (fun z => z.1.2) h
    have h3 := congrArg (fun z => z.2.1) h
    have h4 := congrArg (fun z => z.2.2) h
    exact Prod.ext (Prod.ext (s.apply_injective h1) (s.apply_injective h2))
      (Prod.ext (s.apply_injective h3) (s.apply_injective h4))
  have hEq : (((X.image s.apply).offDiag ×ˢ (X.image s.apply).offDiag).filter
        fun pq => dist pq.1.1 pq.1.2 = dist pq.2.1 pq.2.2) =
      (((X.offDiag ×ˢ X.offDiag).filter
        fun pq => dist pq.1.1 pq.1.2 = dist pq.2.1 pq.2.2).image f) := by
    ext ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_image,
      Prod.exists, f, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩, hne₁⟩, ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, rfl⟩, hne₂⟩⟩, hd⟩
      rw [s.dist_apply, s.dist_apply] at hd
      have hd' : dist x₁ x₂ = dist y₁ y₂ := mul_left_cancel₀ (ne_of_gt s.hscale) hd
      exact ⟨x₁, x₂, y₁, y₂, ⟨⟨⟨hx₁, hx₂, fun h => hne₁ (congrArg s.apply h)⟩,
        ⟨hy₁, hy₂, fun h => hne₂ (congrArg s.apply h)⟩⟩, hd'⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨x₁, x₂, y₁, y₂, ⟨⟨⟨hx₁, hx₂, hne₁⟩, ⟨hy₁, hy₂, hne₂⟩⟩, hd⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      refine ⟨⟨⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩, fun h => hne₁ (s.apply_injective h)⟩,
        ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, rfl⟩, fun h => hne₂ (s.apply_injective h)⟩⟩, ?_⟩
      rw [s.dist_apply, s.dist_apply, hd]
  rw [hEq, Finset.card_image_of_injective _ hf_inj]

end Erdos655
