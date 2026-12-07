module

public import Erdos655.Angular

@[expose] public section

open Filter Finset EuclideanGeometry

namespace Erdos655

/-! ### Section 4.4: Rotations as lines in `ℝ³`, planes, rich planes, and reguli -/

/-- Base point of the Elekes–Sharir line `ℓ_{p,q}` at `u = 0`. -/
noncomputable def esBase (p q : ℝ²) : Fin 3 → ℝ :=
  ![(p 0 + q 0) / 2, (p 1 + q 1) / 2, 0]

/-- Direction vector of the Elekes–Sharir line `ℓ_{p,q}`: `(J(q - p)/2, 1)`. -/
noncomputable def esDir (p q : ℝ²) : Fin 3 → ℝ :=
  ![-(q 1 - p 1) / 2, (q 0 - p 0) / 2, 1]

/-- The Elekes–Sharir line `ℓ_{p,q} ⊂ ℝ³`. -/
noncomputable def esLine (p q : ℝ²) : AffineSubspace ℝ (Fin 3 → ℝ) :=
  AffineSubspace.mk' (esBase p q) (Submodule.span ℝ {esDir p q})

lemma esDir_ne_zero (p q : ℝ²) : esDir p q ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [esDir] at this

lemma isLine3D_esLine (p q : ℝ²) : IsLine3D (esLine p q) := by
  unfold IsLine3D esLine
  rw [AffineSubspace.direction_mk', finrank_span_singleton (esDir_ne_zero p q)]

lemma mem_esLine_iff (p q : ℝ²) (pt : Fin 3 → ℝ) :
    pt ∈ esLine p q ↔ pt = esBase p q + pt 2 • esDir p q := by
  unfold esLine
  rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    have ht2 : t = pt 2 := by
      have := congrFun ht 2
      simp [esBase, esDir, vsub_eq_sub] at this
      linarith
    subst ht2
    ext i
    have hi := congrFun ht i
    simp only [vsub_eq_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · intro h
    refine ⟨pt 2, ?_⟩
    ext i
    have hi := congrFun h i
    simp only [vsub_eq_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith

lemma esBase_mem_esLine (p q : ℝ²) : esBase p q ∈ esLine p q := by
  rw [mem_esLine_iff]; simp [esBase]

lemma esBase_add_smul_mem_esLine (p q : ℝ²) (u : ℝ) :
    esBase p q + u • esDir p q ∈ esLine p q := by
  rw [mem_esLine_iff]
  have h2 : (esBase p q + u • esDir p q) 2 = u := by simp [esBase, esDir]
  rw [h2]

/-- The `n²` lines `ℓ_{p,q}` are distinct (`(p, q) ↦ esLine p q` is injective). -/
lemma esLine_injective : Function.Injective (fun pq : ℝ² × ℝ² => esLine pq.1 pq.2) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
  dsimp only at heq
  have h0 : esBase p₁ q₁ ∈ esLine p₂ q₂ := by rw [← heq]; exact esBase_mem_esLine p₁ q₁
  rw [mem_esLine_iff] at h0
  have h0_2 : (esBase p₁ q₁) 2 = 0 := by simp [esBase]
  rw [h0_2, zero_smul, add_zero] at h0
  have h1 : esBase p₁ q₁ + (1 : ℝ) • esDir p₁ q₁ ∈ esLine p₂ q₂ := by
    rw [← heq]; exact esBase_add_smul_mem_esLine p₁ q₁ 1
  rw [mem_esLine_iff] at h1
  have h1_2 : (esBase p₁ q₁ + (1 : ℝ) • esDir p₁ q₁) 2 = 1 := by simp [esBase, esDir]
  rw [h1_2, one_smul, one_smul, h0] at h1
  have hdir : esDir p₁ q₁ = esDir p₂ q₂ := add_left_cancel h1
  have hb0 := congrFun h0 0; have hb1 := congrFun h0 1
  have hd0 := congrFun hdir 0; have hd1 := congrFun hdir 1
  simp [esBase, esDir] at hb0 hb1 hd0 hd1
  have hp : p₁ = p₂ := by ext i; fin_cases i <;> simp <;> linarith
  have hq : q₁ = q₂ := by ext i; fin_cases i <;> simp <;> linarith
  exact Prod.ext hp hq

/-- Elekes–Sharir map `Φ` sending a rotation (`g.rot ≠ 1`) to `(c.re, c.im, cot(α/2)) ∈ ℝ³`. -/
noncomputable def rotPhi (g : DirectIsom) : Fin 3 → ℝ :=
  let c : ℂ := g.trans / (1 - g.rot)
  let u : ℝ := ((1 + g.rot) / (Complex.I * (1 - g.rot))).re
  ![c.re, c.im, u]

lemma rotPhi_u_eq {g : DirectIsom} (hg : g.rot ≠ 1) :
    (((rotPhi g 2 : ℝ) : ℂ) * Complex.I) * (1 - g.rot) = 1 + g.rot := by
  have h1 : 1 - g.rot ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  set w : ℂ := (1 + g.rot) / (Complex.I * (1 - g.rot))
  have hw_conj : starRingEnd ℂ w = w := by
    have hnorm : starRingEnd ℂ g.rot = g.rot⁻¹ := by
      have hmul : g.rot * starRingEnd ℂ g.rot = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, g.hrot, one_pow, Complex.ofReal_one]
      exact eq_inv_of_mul_eq_one_right hmul
    have hr := g.rot_ne_zero
    simp only [w, map_div₀, map_add, map_one, map_mul, Complex.conj_I, map_sub, hnorm]
    field_simp [h1, hr, Complex.I_ne_zero]
    ring
  have hw_im : w.im = 0 := by
    have := congrArg Complex.im hw_conj
    simp only [Complex.conj_im] at this
    linarith
  have hw_real : (w.re : ℂ) = w := Complex.ext rfl (by simp [hw_im])
  show ((w.re : ℂ) * Complex.I) * (1 - g.rot) = 1 + g.rot
  rw [hw_real]
  simp only [w]
  field_simp [h1, Complex.I_ne_zero]

/-- Lemma 4.5 (part 1): `g.apply p = q ↔ rotPhi g ∈ esLine p q` for any rotation `g` (`g.rot ≠ 1`). -/
lemma mem_esLine_rotPhi_iff {g : DirectIsom} (hg : g.rot ≠ 1) (p q : ℝ²) :
    rotPhi g ∈ esLine p q ↔ g.apply p = q := by
  have h1 : 1 - g.rot ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  have hu := rotPhi_u_eq hg
  set c : ℂ := g.trans / (1 - g.rot)
  set u : ℝ := rotPhi g 2
  have hmem_c : rotPhi g ∈ esLine p q ↔
      c = (e2c p + e2c q) / 2 + ((u : ℂ) / 2) * Complex.I * (e2c q - e2c p) := by
    rw [mem_esLine_iff]
    constructor
    · intro h
      have h0 := congrFun h 0; have h1' := congrFun h 1
      simp only [rotPhi, esBase, esDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
      apply Complex.ext
      · simp [c, u, rotPhi, e2c] at h0 ⊢; linarith
      · simp [c, u, rotPhi, e2c] at h1' ⊢; linarith
    · intro hc
      ext i
      fin_cases i
      · have hre := congrArg Complex.re hc
        simp only [rotPhi, esBase, esDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, u] at hre ⊢
        simp [e2c] at hre ⊢; linarith
      · have him := congrArg Complex.im hc
        simp only [rotPhi, esBase, esDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, u] at him ⊢
        simp [e2c] at him ⊢; linarith
      · simp [rotPhi, esBase, esDir]
  rw [hmem_c]
  have happly_c : g.apply p = q ↔ g.rot * e2c p + g.trans = e2c q := by
    constructor
    · intro h; simpa [DirectIsom.apply] using congrArg e2c h
    · intro h; apply e2c_injective; simpa [DirectIsom.apply] using h
  rw [happly_c]
  have h2c : (1 - g.rot) * c = g.trans := mul_div_cancel₀ _ h1
  constructor
  · intro hc
    have hmul := congrArg (fun z => (1 - g.rot) * (2 * z)) hc
    have hL : (1 - g.rot) * (2 * c) = 2 * g.trans := by linear_combination 2 * h2c
    have hR : (1 - g.rot) * (2 * ((e2c p + e2c q) / 2 + ((u : ℂ) / 2) * Complex.I * (e2c q - e2c p))) =
        (1 - g.rot) * (e2c p + e2c q) + (1 + g.rot) * (e2c q - e2c p) := by
      have : (1 - g.rot) * (2 * ((e2c p + e2c q) / 2 + ((u : ℂ) / 2) * Complex.I * (e2c q - e2c p))) =
          (1 - g.rot) * (e2c p + e2c q) + (((u : ℂ) * Complex.I) * (1 - g.rot)) * (e2c q - e2c p) := by ring
      rw [this, hu]
    rw [hL, hR] at hmul
    linear_combination (1 / 2 : ℂ) * hmul
  · intro hgq
    apply mul_left_cancel₀ (show (2 : ℂ) * (1 - g.rot) ≠ 0 from mul_ne_zero (by norm_num) h1)
    have hL : 2 * (1 - g.rot) * c = 2 * g.trans := by linear_combination 2 * h2c
    have hR : 2 * (1 - g.rot) * ((e2c p + e2c q) / 2 + ((u : ℂ) / 2) * Complex.I * (e2c q - e2c p)) =
        (1 - g.rot) * (e2c p + e2c q) + (1 + g.rot) * (e2c q - e2c p) := by
      have : 2 * (1 - g.rot) * ((e2c p + e2c q) / 2 + ((u : ℂ) / 2) * Complex.I * (e2c q - e2c p)) =
          (1 - g.rot) * (e2c p + e2c q) + (((u : ℂ) * Complex.I) * (1 - g.rot)) * (e2c q - e2c p) := by ring
      rw [this, hu]
    rw [hL, hR]
    linear_combination 2 * hgq

/-- Lemma 4.5 (part 2): `rotPhi` is injective on rotations (`g.rot ≠ 1`). -/
lemma rotPhi_inj {g₁ g₂ : DirectIsom} (h₁ : g₁.rot ≠ 1) (h₂ : g₂.rot ≠ 1)
    (heq : rotPhi g₁ = rotPhi g₂) : g₁ = g₂ := by
  have hu₁ := rotPhi_u_eq h₁
  have hu₂ := rotPhi_u_eq h₂
  have h2 : rotPhi g₁ 2 = rotPhi g₂ 2 := congrFun heq 2
  set u : ℂ := ((rotPhi g₁ 2 : ℝ) : ℂ)
  have hu₁' : (u * Complex.I) * (1 - g₁.rot) = 1 + g₁.rot := hu₁
  have hu₂' : (u * Complex.I) * (1 - g₂.rot) = 1 + g₂.rot := by simpa [u, h2] using hu₂
  have hden : u * Complex.I + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [u] at hre
  have hrot : g₁.rot = g₂.rot := by
    have e1 : (u * Complex.I + 1) * g₁.rot = u * Complex.I - 1 := by linear_combination -hu₁'
    have e2 : (u * Complex.I + 1) * g₂.rot = u * Complex.I - 1 := by linear_combination -hu₂'
    exact mul_left_cancel₀ hden (e1.trans e2.symm)
  have hc0 := congrFun heq 0; have hc1 := congrFun heq 1
  simp only [rotPhi, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
  have hc_eq : g₁.trans / (1 - g₁.rot) = g₂.trans / (1 - g₂.rot) := Complex.ext hc0 hc1
  rw [hrot] at hc_eq
  have htr : g₁.trans = g₂.trans :=
    (div_left_inj' (sub_ne_zero.mpr (Ne.symm h₂))).mp hc_eq
  exact DirectIsom.ext hrot htr

/-- Surjectivity of `rotPhi`: every `pt ∈ ℝ³` is `rotPhi g` for some rotation `g` (`g.rot ≠ 1`). -/
lemma rotPhi_surj (pt : Fin 3 → ℝ) : ∃ g : DirectIsom, g.rot ≠ 1 ∧ rotPhi g = pt := by
  set u : ℝ := pt 2
  set c : ℂ := ⟨pt 0, pt 1⟩
  have hden : (u : ℂ) * Complex.I + 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  set r : ℂ := ((u : ℂ) * Complex.I - 1) / ((u : ℂ) * Complex.I + 1)
  have hr_norm : ‖r‖ = 1 := by
    rw [norm_div]
    have h1 : ‖(u : ℂ) * Complex.I - 1‖ ^ 2 = u ^ 2 + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h2 : ‖(u : ℂ) * Complex.I + 1‖ ^ 2 = u ^ 2 + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have heq : ‖(u : ℂ) * Complex.I - 1‖ = ‖(u : ℂ) * Complex.I + 1‖ := by
      nlinarith [norm_nonneg ((u : ℂ) * Complex.I - 1), norm_nonneg ((u : ℂ) * Complex.I + 1)]
    rw [heq, div_self (norm_ne_zero_iff.mpr hden)]
  have hr_ne1 : r ≠ 1 := by
    intro h1
    have := (div_eq_one_iff_eq hden).mp h1
    have hre := congrArg Complex.re this
    simp at hre
    norm_num at hre
  let g : DirectIsom := ⟨r, hr_norm, (1 - r) * c⟩
  refine ⟨g, hr_ne1, ?_⟩
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr_ne1)
  have hc_rec : g.trans / (1 - g.rot) = c := mul_div_cancel_left₀ c h1r
  have hu_rec : (1 + r) / (Complex.I * (1 - r)) = (u : ℂ) := by
    have hsum : 1 + r = (2 * (u : ℂ) * Complex.I) / ((u : ℂ) * Complex.I + 1) := by
      simp only [r]; field_simp [hden]; ring
    have hdiff : 1 - r = 2 / ((u : ℂ) * Complex.I + 1) := by
      simp only [r]; field_simp [hden]; ring
    rw [hsum, hdiff]
    field_simp [hden, Complex.I_ne_zero]
  ext i
  fin_cases i
  · simp [rotPhi, hc_rec, c]
  · simp [rotPhi, hc_rec, c]
  · simp [rotPhi, g, hu_rec, u]

/-! ### Planes in `ℝ³` (Lemma 4.6) -/

/-- Normal form of a plane `Pl ⊂ ℝ³`: `∃ n ≠ 0, d, ∀ x, x ∈ Pl ↔ n 0 * x 0 + n 1 * x 1 + n 2 * x 2 = d`. -/
lemma exists_plane_eq {Pl : AffineSubspace ℝ (Fin 3 → ℝ)} (hPl : IsPlane3D Pl) :
    ∃ (n : Fin 3 → ℝ) (d : ℝ), n ≠ 0 ∧
      ∀ x : Fin 3 → ℝ, x ∈ Pl ↔ n 0 * x 0 + n 1 * x 1 + n 2 * x 2 = d := by
  unfold IsPlane3D at hPl
  have hne : (Pl : Set (Fin 3 → ℝ)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : Pl = ⊥ := SetLike.coe_injective (by simp [hemp])
    rw [this, AffineSubspace.direction_bot, finrank_bot] at hPl
    omega
  obtain ⟨x₀, hx₀⟩ := hne
  have hquot : Module.finrank ℝ ((Fin 3 → ℝ) ⧸ Pl.direction) = 1 := by
    have h1 := Submodule.finrank_quotient_add_finrank Pl.direction
    have h3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    omega
  have hne_q : Nontrivial ((Fin 3 → ℝ) ⧸ Pl.direction) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ ((Fin 3 → ℝ) ⧸ Pl.direction))
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : (Fin 3 → ℝ) ⧸ Pl.direction)
  let e : ((Fin 3 → ℝ) ⧸ Pl.direction) ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hquot, Module.finrank_self])
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := e.toLinearMap.comp Pl.direction.mkQ
  have hφ_ne : φ ≠ 0 := by
    intro h0
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective Pl.direction q₀
    have hv := LinearMap.congr_fun h0 v
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
      LinearEquiv.coe_toLinearMap] at hv
    exact hq₀ (e.injective (hv.trans e.map_zero.symm))
  have hker_eq : Pl.direction = LinearMap.ker φ := by
    ext v
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.mkQ_apply,
      LinearEquiv.coe_toLinearMap, map_eq_zero_iff e e.injective, Submodule.Quotient.mk_eq_zero]
  let n : Fin 3 → ℝ := fun i => φ (Pi.single i 1)
  have hφ_eval : ∀ v : Fin 3 → ℝ, φ v = n 0 * v 0 + n 1 * v 1 + n 2 * v 2 := by
    intro v
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, n]
    ring
  have hn_ne : n ≠ 0 := by
    intro hn0
    apply hφ_ne
    apply LinearMap.ext
    intro v
    rw [hφ_eval v, hn0]; simp
  refine ⟨n, φ x₀, hn_ne, fun x => ?_⟩
  constructor
  · intro hx
    have hmem : x -ᵥ x₀ ∈ LinearMap.ker φ := hker_eq ▸ AffineSubspace.vsub_mem_direction hx hx₀
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at hmem
    rw [← hφ_eval x]; exact hmem
  · intro heq
    have hmem : x -ᵥ x₀ ∈ Pl.direction := by
      rw [hker_eq, LinearMap.mem_ker, vsub_eq_sub, map_sub, hφ_eval x, heq, sub_self]
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem hx₀

/-- Lemma 4.6 (planes): if a plane `Pl ⊂ ℝ³` contains at least one line `esLine p q`,
there is a unique indirect isometry `H_Pl` such that `esLine p q ⊆ Pl ↔ q = H_Pl.apply p`,
and distinct planes give distinct indirect isometries. -/
lemma exists_indirectIsom_of_plane {Pl : AffineSubspace ℝ (Fin 3 → ℝ)} (hPl : IsPlane3D Pl)
    (hhas : ∃ p q : ℝ², (esLine p q : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))) :
    ∃ H : IndirectIsom, ∀ p q : ℝ²,
      ((esLine p q : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))) ↔ q = H.apply p := by
  obtain ⟨n, d, hn0, hPleq⟩ := exists_plane_eq hPl
  -- First show (n 0, n 1) ≠ (0, 0), else n 2 ≠ 0 and no esLine lies in Pl
  have hn01 : n 0 ^ 2 + n 1 ^ 2 ≠ 0 := by
    intro h0
    have hn0' : n 0 = 0 := by nlinarith
    have hn1' : n 1 = 0 := by nlinarith
    have hn2' : n 2 ≠ 0 := by
      intro h2; apply hn0; ext i; fin_cases i <;> simp [hn0', hn1', h2]
    obtain ⟨p₀, q₀, hsub⟩ := hhas
    have h0' := (hPleq _).mp (hsub (esBase_mem_esLine p₀ q₀))
    have h1' := (hPleq _).mp (hsub (esBase_add_smul_mem_esLine p₀ q₀ 1))
    simp [esBase, esDir, hn0', hn1'] at h0' h1'
    exact hn2' (by linarith)
  set r : ℝ := Real.sqrt (n 0 ^ 2 + n 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hn01))
  let v : ℂ := ⟨n 0 / r, n 1 / r⟩
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [v]
      have hrsq : r ^ 2 = n 0 ^ 2 + n 1 ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [ne_of_gt hr_pos]
      linarith
    nlinarith [norm_nonneg v]
  let c' : ℝ := n 2 / r
  let d' : ℝ := d / r
  let H : IndirectIsom :=
    { rot := -(v ^ 2)
      hrot := by simp [hv_norm]
      trans := v * ((2 * d' : ℝ) + (2 * c' : ℝ) * Complex.I) }
  refine ⟨H, fun p q => ?_⟩
  -- esLine p q ⊆ Pl ↔ base ∈ Pl ∧ (base + dir) ∈ Pl
  have hsub_iff : ((esLine p q : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))) ↔
      (n 0 * ((p 0 + q 0) / 2) + n 1 * ((p 1 + q 1) / 2) = d ∧
       n 0 * (-(q 1 - p 1) / 2) + n 1 * ((q 0 - p 0) / 2) + n 2 = 0) := by
    constructor
    · intro hsub
      have h0 := (hPleq _).mp (hsub (esBase_mem_esLine p q))
      have h1 := (hPleq _).mp (hsub (esBase_add_smul_mem_esLine p q 1))
      simp [esBase, esDir] at h0 h1
      constructor <;> linarith
    · rintro ⟨h0, h1⟩ pt hpt
      change pt ∈ esLine p q at hpt
      rw [mem_esLine_iff] at hpt
      change pt ∈ Pl
      rw [hPleq, hpt]
      simp [esBase, esDir]
      linear_combination h0 + pt 2 * h1
  rw [hsub_iff]
  -- Divide by r > 0 and rewrite in terms of star v * e2c q = -star(star v * e2c p) + (2 d' + 2 c' i)
  have hdiv_iff : (n 0 * ((p 0 + q 0) / 2) + n 1 * ((p 1 + q 1) / 2) = d ∧
      n 0 * (-(q 1 - p 1) / 2) + n 1 * ((q 0 - p 0) / 2) + n 2 = 0) ↔
      (v.re * (p 0 + q 0) + v.im * (p 1 + q 1) = 2 * d' ∧
       v.re * (q 1 - p 1) - v.im * (q 0 - p 0) = 2 * c') := by
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    simp only [v, d', c']
    constructor
    · rintro ⟨h0, h1⟩
      constructor
      · field_simp [hrne]; linarith
      · field_simp [hrne]; linarith
    · rintro ⟨h0, h1⟩
      constructor
      · have := congrArg (· * r) h0; field_simp [hrne] at this; linarith
      · have := congrArg (· * r) h1; field_simp [hrne] at this; linarith
  rw [hdiv_iff]
  have hq_iff : q = H.apply p ↔
      starRingEnd ℂ v * e2c q = -starRingEnd ℂ (starRingEnd ℂ v * e2c p) +
        ((2 * d' : ℝ) + (2 * c' : ℝ) * Complex.I) := by
    have hv_mul : starRingEnd ℂ v * v = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv_norm, one_pow, Complex.ofReal_one]
    have hconj_v : starRingEnd ℂ v * (-(v ^ 2)) = -v := by
      calc starRingEnd ℂ v * (-(v ^ 2)) = -((starRingEnd ℂ v * v) * v) := by ring
        _ = -v := by rw [hv_mul, one_mul]
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
    constructor
    · intro hq
      have h1 : e2c q = -(v ^ 2) * starRingEnd ℂ (e2c p) + v * ((2 * d' : ℝ) + (2 * c' : ℝ) * Complex.I) := by
        simpa [H, IndirectIsom.apply] using congrArg e2c hq
      calc starRingEnd ℂ v * e2c q
          = starRingEnd ℂ v * (-(v ^ 2)) * starRingEnd ℂ (e2c p) +
              (starRingEnd ℂ v * v) * ((2 * d' : ℝ) + (2 * c' : ℝ) * Complex.I) := by rw [h1]; ring
        _ = -v * starRingEnd ℂ (e2c p) + ((2 * d' : ℝ) + (2 * c' : ℝ) * Complex.I) := by
            rw [hconj_v, hv_mul, one_mul]
        _ = -starRingEnd ℂ (starRingEnd ℂ v * e2c p) + ((2 * d' : ℝ) + (2 * c' : ℝ) * Complex.I) := by
            simp [map_mul]
    · intro hstar
      apply e2c_injective
      simp only [H, IndirectIsom.apply, e2c_c2e]
      have hmul := congrArg (fun z => v * z) hstar
      have hL : v * (starRingEnd ℂ v * e2c q) = e2c q := by
        calc v * (starRingEnd ℂ v * e2c q) = (starRingEnd ℂ v * v) * e2c q := by ring
          _ = e2c q := by rw [hv_mul, one_mul]
      rw [hL] at hmul
      rw [hmul]
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
  rw [hq_iff, Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, e2c]
  constructor
  · rintro ⟨h0, h1⟩; constructor <;> linarith
  · rintro ⟨h0, h1⟩; constructor <;> linarith

/-- Distinct planes containing at least one `esLine` give distinct indirect isometries. -/
lemma plane_eq_of_same_indirectIsom {Pl₁ Pl₂ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hPl₁ : IsPlane3D Pl₁) (hPl₂ : IsPlane3D Pl₂) {H : IndirectIsom}
    (h₁ : ∀ p q : ℝ², ((esLine p q : Set (Fin 3 → ℝ)) ⊆ (Pl₁ : Set (Fin 3 → ℝ))) ↔ q = H.apply p)
    (h₂ : ∀ p q : ℝ², ((esLine p q : Set (Fin 3 → ℝ)) ⊆ (Pl₂ : Set (Fin 3 → ℝ))) ↔ q = H.apply p) :
    Pl₁ = Pl₂ := by
  -- Every point on esLine p (H.apply p) lies in both Pl₁ and Pl₂.
  -- Since p ↦ esBase p (H.apply p) and direction span all of Pl₁, show Pl₁ ≤ Pl₂!
  -- Actually even simpler: compare their normal equations using 3 non-collinear points on Pl₁ ∩ Pl₂!
  obtain ⟨n₁, d₁, hn₁0, hEq₁⟩ := exists_plane_eq hPl₁
  obtain ⟨n₂, d₂, hn₂0, hEq₂⟩ := exists_plane_eq hPl₂
  -- Pick two points p₁, p₂ ∈ ℝ² with H.apply p₁ - p₁ ≠ 0 or just use the union of lines esLine p (H p):
  -- Every line esLine p (H p) lies in BOTH Pl₁ and Pl₂!
  -- Take three points: base(0), base(0) + dir(0), and base(p) for p not on esLine 0 (H 0)!
  have hsub1 : ∀ p : ℝ², (esLine p (H.apply p) : Set (Fin 3 → ℝ)) ⊆ (Pl₁ : Set (Fin 3 → ℝ)) :=
    fun p => (h₁ p (H.apply p)).mpr rfl
  have hsub2 : ∀ p : ℝ², (esLine p (H.apply p) : Set (Fin 3 → ℝ)) ⊆ (Pl₂ : Set (Fin 3 → ℝ)) :=
    fun p => (h₂ p (H.apply p)).mpr rfl
  -- Show Pl₁ and Pl₂ share a 2D set of points: for every p ∈ ℝ², esBase p (H p) and esBase p (H p) + esDir p (H p) are in both!
  -- In fact, pick v ∈ ℂ with ‖v‖ = 1 and -v² = H.rot? Even simpler: Pl₁ ∩ Pl₂ contains a base point x₀ and TWO linearly independent direction vectors!
  -- Vector 1: esDir 0 (H.apply 0) (has 3rd coord = 1).
  -- Vector 2: esBase p (H.apply p) - esBase 0 (H.apply 0) (has 3rd coord = 0!). We just need some p with this ≠ 0!
  have hex_p : ∃ p : ℝ², esBase p (H.apply p) ≠ esBase 0 (H.apply 0) := by
    by_contra hall
    push Not at hall
    -- If (p + H p)/2 = (0 + H 0)/2 for all p, then H p - H 0 = -p, i.e., H.rot * conj p = -p for all p!
    -- Plug in p = 1 and p = i: H.rot * 1 = -1 AND H.rot * (-i) = -i ⇒ H.rot = 1, contradiction!
    have h1 := hall (c2e 1)
    have hi := hall (c2e Complex.I)
    have h1_0 := congrFun h1 0; have h1_1 := congrFun h1 1
    have hi_0 := congrFun hi 0; have hi_1 := congrFun hi 1
    have h1c : e2c (H.apply (c2e 1)) - e2c (H.apply 0) = -1 := by
      apply Complex.ext <;> simp [esBase, e2c, c2e] at h1_0 h1_1 ⊢ <;> linarith
    have hic : e2c (H.apply (c2e Complex.I)) - e2c (H.apply 0) = -Complex.I := by
      apply Complex.ext <;> simp [esBase, e2c, c2e] at hi_0 hi_1 ⊢ <;> linarith
    simp [IndirectIsom.apply, e2c_zero] at h1c hic
    have hrot1 : H.rot = -1 := h1c
    rw [hrot1] at hic
    have hre := congrArg Complex.re hic
    norm_num at hre
  obtain ⟨p, hp⟩ := hex_p
  let x₀ : Fin 3 → ℝ := esBase 0 (H.apply 0)
  let v₁ : Fin 3 → ℝ := esDir 0 (H.apply 0)
  let v₂ : Fin 3 → ℝ := esBase p (H.apply p) - x₀
  have hx₀1 : x₀ ∈ Pl₁ := hsub1 0 (esBase_mem_esLine 0 _)
  have hx₀2 : x₀ ∈ Pl₂ := hsub2 0 (esBase_mem_esLine 0 _)
  have hv₁1 : v₁ ∈ Pl₁.direction := by
    have h1 : x₀ + (1 : ℝ) • v₁ ∈ Pl₁ := hsub1 0 (esBase_add_smul_mem_esLine 0 _ 1)
    simpa [vsub_eq_sub, x₀, v₁] using AffineSubspace.vsub_mem_direction h1 hx₀1
  have hv₁2 : v₁ ∈ Pl₂.direction := by
    have h1 : x₀ + (1 : ℝ) • v₁ ∈ Pl₂ := hsub2 0 (esBase_add_smul_mem_esLine 0 _ 1)
    simpa [vsub_eq_sub, x₀, v₁] using AffineSubspace.vsub_mem_direction h1 hx₀2
  have hv₂1 : v₂ ∈ Pl₁.direction := by
    have h1 : esBase p (H.apply p) ∈ Pl₁ := hsub1 p (esBase_mem_esLine p _)
    simpa [vsub_eq_sub, v₂] using AffineSubspace.vsub_mem_direction h1 hx₀1
  have hv₂2 : v₂ ∈ Pl₂.direction := by
    have h1 : esBase p (H.apply p) ∈ Pl₂ := hsub2 p (esBase_mem_esLine p _)
    simpa [vsub_eq_sub, v₂] using AffineSubspace.vsub_mem_direction h1 hx₀2
  -- v₁ and v₂ are linearly independent because v₁ 2 = 1 and v₂ 2 = 0 and v₂ ≠ 0!
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg2 := congrFun hg 2
    simp [Fin.sum_univ_two, v₁, v₂, x₀, esBase, esDir] at hg2
    have hg0 : g 0 = 0 := hg2
    have hg1v2 : g 1 • v₂ = 0 := by
      simpa [Fin.sum_univ_two, hg0] using hg
    have hv₂_ne : v₂ ≠ 0 := sub_ne_zero.mpr hp
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hg1v2).resolve_right hv₂_ne
    intro i; fin_cases i <;> assumption
  let W : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ (Set.range ![v₁, v₂])
  have hW_dim : Module.finrank ℝ W = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hW1 : W ≤ Pl₁.direction := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hv₁1
    · exact hv₂1
  have hW2 : W ≤ Pl₂.direction := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hv₁2
    · exact hv₂2
  have hdir_eq : Pl₁.direction = Pl₂.direction := by
    have e1 := Submodule.eq_of_le_of_finrank_eq hW1 (by rw [hW_dim, hPl₁])
    have e2 := Submodule.eq_of_le_of_finrank_eq hW2 (by rw [hW_dim, hPl₂])
    exact e1.symm.trans e2
  exact (AffineSubspace.eq_iff_direction_eq_of_mem hx₀1 hx₀2).mpr hdir_eq

/-- Every plane `Pl` contains at most `|X|` of the lines `esLine p q` (`p, q ∈ X`). -/
lemma card_esLines_in_plane_le (X : Finset ℝ²) {Pl : AffineSubspace ℝ (Fin 3 → ℝ)} (hPl : IsPlane3D Pl) :
    (by classical exact ((X ×ˢ X).filter fun pq =>
      (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card) ≤ X.card := by
  classical
  by_cases hhas : ∃ p q : ℝ², (esLine p q : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))
  · obtain ⟨H, hH⟩ := exists_indirectIsom_of_plane hPl hhas
    have hsub : (X ×ˢ X).filter (fun pq => (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))) ⊆
        X.image fun p => (p, H.apply p) := by
      intro ⟨p, q⟩ hpq
      obtain ⟨hprod, hline⟩ := Finset.mem_filter.mp hpq
      have hq : q = H.apply p := (hH p q).mp hline
      exact Finset.mem_image.mpr ⟨p, (Finset.mem_product.mp hprod).1, Prod.ext rfl hq.symm⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  · have hemp : (X ×ˢ X).filter (fun pq => (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro pq _ hsub
      exact hhas ⟨pq.1, pq.2, hsub⟩
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-! ### Few rich planes (Lemma 4.7) -/

/-- Lemma 4.7: Given `HypMP`, for all `σ ∈ (0, 1]` and `ε > 0`, there exists `N₁` such that
for any `X` satisfying `(G)` with `|X| ≥ N₁`, any finite set of planes each containing at least
`σ |X|` lines `esLine p q` (`p, q ∈ X`) has cardinality `< ε |X|`. -/
lemma lem_richplanes (hMP : HypMP) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) → N₁ ≤ X.card →
      ∀ (Ps : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
        (∀ Pl ∈ Ps, IsPlane3D Pl ∧
          σ * (X.card : ℝ) ≤ (((by classical exact ((X ×ˢ X).filter fun pq =>
            (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card : ℕ)) : ℝ)) →
        (Ps.card : ℝ) < ε * (X.card : ℝ) := by
  classical
  obtain ⟨c', σ₀, hc', hσ₀_pos, hσ₀_le, hmp⟩ := hMP (ε / 2) (σ / 2) (by positivity) (by positivity)
  -- Choose N₁ large enough so c' * N₁ ^ σ₀ > 4 and c' * N₁ > 6 and N₁ ≥ 1
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, 1 ≤ N₁ ∧ 4 < c' * (N₁ : ℝ) ^ σ₀ ∧ 6 < c' * (N₁ : ℝ) := by
    let M : ℝ := max (max ((5 / c') ^ (1 / σ₀)) (7 / c')) 1
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
    have hN_ge1 : 1 ≤ N := by exact_mod_cast le_of_lt hN1
    have hN_pow : (5 / c') ^ (1 / σ₀) < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN_lin : 7 / c' < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    refine ⟨N, hN_ge1, ?_, ?_⟩
    · have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hN_pow hσ₀_pos
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hσ₀_pos), Real.rpow_one] at h1
      have : 5 < c' * (N : ℝ) ^ σ₀ := by
        have := mul_lt_mul_of_pos_left h1 hc'
        rwa [mul_div_cancel₀ _ (ne_of_gt hc')] at this
      linarith
    · have := mul_lt_mul_of_pos_left hN_lin hc'
      rw [mul_div_cancel₀ _ (ne_of_gt hc')] at this
      linarith
  refine ⟨N₁, fun X hG hn Ps hPs => ?_⟩
  by_contra hge
  push Not at hge
  -- Y = X ∪ reflectX(X)
  let RX : Finset ℝ² := X.image IndirectIsom.reflectX.apply
  let Y : Finset ℝ² := X ∪ RX
  have hY_low : (X.card : ℝ) ≤ (Y.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_left
  have hY_up : (Y.card : ℝ) ≤ 2 * (X.card : ℝ) := by
    have h1 : Y.card ≤ X.card + RX.card := Finset.card_union_le _ _
    have h2 : RX.card ≤ X.card := Finset.card_image_le
    have h3 : Y.card ≤ 2 * X.card := by omega
    exact_mod_cast h3
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast (by omega : 0 < X.card)
  -- For each Pl ∈ Ps, extract its indirect isometry H_Pl and direct isometry g_Pl = reflectX ∘ H_Pl
  have hex_H : ∀ Pl ∈ Ps, ∃ H : IndirectIsom,
      ∀ p q : ℝ², ((esLine p q : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))) ↔ q = H.apply p := by
    intro Pl hPl
    obtain ⟨hPl_dim, hcount⟩ := hPs Pl hPl
    have hpos : 0 < ((X ×ˢ X).filter fun pq =>
        (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card := by
      have : (0 : ℝ) < σ * (X.card : ℝ) := mul_pos hσ hX_pos
      have : (0 : ℝ) < (((X ×ˢ X).filter fun pq =>
        (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))).card : ℝ) := lt_of_lt_of_le this hcount
      exact_mod_cast this
    obtain ⟨pq, hpq⟩ := Finset.card_pos.mp hpos
    exact exists_indirectIsom_of_plane hPl_dim ⟨pq.1, pq.2, (Finset.mem_filter.mp hpq).2⟩
  let H_of : AffineSubspace ℝ (Fin 3 → ℝ) → IndirectIsom := fun Pl =>
    if h : Pl ∈ Ps then (hex_H Pl h).choose else IndirectIsom.reflectX
  let g_of : AffineSubspace ℝ (Fin 3 → ℝ) → DirectIsom := fun Pl =>
    (H_of Pl).toDirectViaReflectX
  have hg_inj : Set.InjOn g_of (Ps : Set (AffineSubspace ℝ (Fin 3 → ℝ))) := by
    intro Pl₁ h₁ Pl₂ h₂ heq
    have hH_eq : H_of Pl₁ = H_of Pl₂ := IndirectIsom.toDirectViaReflectX_injective heq
    have hspec₁ := (hex_H Pl₁ h₁).choose_spec
    have hspec₂ := (hex_H Pl₂ h₂).choose_spec
    have h1' : H_of Pl₁ = (hex_H Pl₁ h₁).choose := by simp only [H_of, Finset.mem_coe.mp h₁, ↓reduceDIte]
    have h2' : H_of Pl₂ = (hex_H Pl₂ h₂).choose := by simp only [H_of, Finset.mem_coe.mp h₂, ↓reduceDIte]
    rw [← h1'] at hspec₁
    rw [← h2', ← hH_eq] at hspec₂
    exact plane_eq_of_same_indirectIsom (hPs Pl₁ h₁).1 (hPs Pl₂ h₂).1 hspec₁ hspec₂
  let S : Finset DirectIsom := Ps.image g_of
  have hS_card : S.card = Ps.card := Finset.card_image_of_injOn hg_inj
  have hS_ge : (ε / 2) * (Y.card : ℝ) ≤ (S.card : ℝ) := by
    rw [hS_card]; nlinarith
  have hS_rich : ∀ g ∈ S, (σ / 2) * (Y.card : ℝ) ≤ (g.matchesCount Y : ℝ) := by
    intro g hg
    obtain ⟨Pl, hPl, rfl⟩ := Finset.mem_image.mp hg
    have hspec := (hex_H Pl hPl).choose_spec
    have hH : H_of Pl = (hex_H Pl hPl).choose := by simp only [H_of, hPl, ↓reduceDIte]
    rw [← hH] at hspec
    have hcount_Pl := (hPs Pl hPl).2
    -- Every (p, q) ∈ X × X with esLine p q ⊆ Pl has q = H_Pl p, so g_Pl p = reflectX q ∈ RX ⊆ Y!
    let LPl := (X ×ˢ X).filter fun pq => (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ (Pl : Set (Fin 3 → ℝ))
    have hcard_le : LPl.card ≤ (g_of Pl).matchesCount Y := by
      unfold DirectIsom.matchesCount
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro pq hpq
        obtain ⟨hprod, hline⟩ := Finset.mem_filter.mp hpq
        obtain ⟨hpX, hqX⟩ := Finset.mem_product.mp hprod
        have hq : pq.2 = (H_of Pl).apply pq.1 := (hspec pq.1 pq.2).mp hline
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hpX, Finset.mem_union_right _ ?_⟩
        refine Finset.mem_image.mpr ⟨pq.2, hqX, ?_⟩
        rw [hq]
        exact (IndirectIsom.apply_toDirectViaReflectX (H_of Pl) pq.1).symm
      · intro pq₁ hpq₁ pq₂ hpq₂ hfst
        have hq₁ : pq₁.2 = (H_of Pl).apply pq₁.1 := (hspec _ _).mp (Finset.mem_filter.mp hpq₁).2
        have hq₂ : pq₂.2 = (H_of Pl).apply pq₂.1 := (hspec _ _).mp (Finset.mem_filter.mp hpq₂).2
        exact Prod.ext hfst (by rw [hq₁, hq₂, hfst])
    have hcard_leR : (LPl.card : ℝ) ≤ ((g_of Pl).matchesCount Y : ℝ) := by exact_mod_cast hcard_le
    nlinarith
  -- Apply HypMP to (Y, S)
  rcases hmp Y S hS_ge hS_rich with ⟨L, hLdim, hLrich⟩ | ⟨c, r, hr, hCrich⟩
  · -- Line case: Y = X ∪ RX has at most 2 + 2 = 4 points on L!
    -- ReflectX is an affine equivalence, so RX also satisfies NonTrilinear
    have hRX_le : (RX.filter fun p => p ∈ L).card ≤ 2 := by
      -- Map L back by reflectX (an involutive linear isometry)
      let refLin : ℝ² ≃ₗ[ℝ] ℝ² :=
        { toFun := IndirectIsom.reflectX.apply
          invFun := IndirectIsom.reflectX.apply
          left_inv := IndirectIsom.reflectX_apply_self
          right_inv := IndirectIsom.reflectX_apply_self
          map_add' := fun a b => by
            apply e2c_injective; simp [IndirectIsom.reflectX, IndirectIsom.apply, e2c_add]
          map_smul' := fun t a => by
            apply e2c_injective; simp [IndirectIsom.reflectX, IndirectIsom.apply, e2c_smul] }
      let L' : AffineSubspace ℝ ℝ² := L.map refLin.toAffineEquiv.toAffineMap
      have hL'dim : Module.finrank ℝ L'.direction = 1 := by
        rw [AffineSubspace.map_direction]
        have hlin : refLin.toAffineEquiv.toAffineMap.linear = refLin.toLinearMap := rfl
        rw [hlin, LinearEquiv.finrank_map_eq refLin L.direction, hLdim]
      have hsub : RX.filter (fun p => p ∈ L) ⊆ (X.filter fun x => x ∈ L').image IndirectIsom.reflectX.apply := by
        intro p hp
        obtain ⟨hpRX, hpL⟩ := Finset.mem_filter.mp hp
        obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hpRX
        refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, ?_⟩, rfl⟩
        exact ⟨IndirectIsom.reflectX.apply x, hpL, IndirectIsom.reflectX_apply_self x⟩
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (card_on_line_le_two hG.1 L' hL'dim))
    have hY_le4 : (Y.filter fun p => p ∈ L).card ≤ 4 := by
      have hsub : Y.filter (fun p => p ∈ L) ⊆ (X.filter fun p => p ∈ L) ∪ (RX.filter fun p => p ∈ L) := by
        intro p hp
        obtain ⟨hpY, hpL⟩ := Finset.mem_filter.mp hp
        rcases Finset.mem_union.mp hpY with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hpL⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hpL⟩)
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (add_le_add (card_on_line_le_two hG.1 L hLdim) hRX_le))
    have hY_le4R : ((Y.filter fun p => p ∈ L).card : ℝ) ≤ 4 := by exact_mod_cast hY_le4
    have hN_le_Y : (N₁ : ℝ) ≤ (Y.card : ℝ) := le_trans (by exact_mod_cast hn) hY_low
    have hpow_le : (N₁ : ℝ) ^ σ₀ ≤ (Y.card : ℝ) ^ σ₀ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le_Y (le_of_lt hσ₀_pos)
    have h4lt : 4 < c' * (Y.card : ℝ) ^ σ₀ := lt_of_lt_of_le hN₁.2.1 (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hc'))
    linarith
  · -- Circle case: Y = X ∪ RX has at most 3 + 3 = 6 points on any circle!
    have hRX_le : (RX.filter fun p => dist p c = r).card ≤ 3 := by
      let c' := IndirectIsom.reflectX.apply c
      have hsub : RX.filter (fun p => dist p c = r) ⊆
          (X.filter fun x => dist x c' = r).image IndirectIsom.reflectX.apply := by
        intro p hp
        obtain ⟨hpRX, hdist⟩ := Finset.mem_filter.mp hp
        obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hpRX
        refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, ?_⟩, rfl⟩
        have := IndirectIsom.reflectX_dist (IndirectIsom.reflectX.apply x) c
        rw [IndirectIsom.reflectX_apply_self] at this
        linarith
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (card_on_circle_le_three hG.2 c' r))
    have hY_le6 : (Y.filter fun p => dist p c = r).card ≤ 6 := by
      have hsub : Y.filter (fun p => dist p c = r) ⊆
          (X.filter fun p => dist p c = r) ∪ (RX.filter fun p => dist p c = r) := by
        intro p hp
        obtain ⟨hpY, hd⟩ := Finset.mem_filter.mp hp
        rcases Finset.mem_union.mp hpY with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hd⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hd⟩)
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (add_le_add (card_on_circle_le_three hG.2 c r) hRX_le))
    have hY_le6R : ((Y.filter fun p => dist p c = r).card : ℝ) ≤ 6 := by exact_mod_cast hY_le6
    have hN_le_Y : (N₁ : ℝ) ≤ (Y.card : ℝ) := le_trans (by exact_mod_cast hn) hY_low
    have h6lt : 6 < c' * (Y.card : ℝ) := lt_of_lt_of_le hN₁.2.2 (mul_le_mul_of_nonneg_left hN_le_Y (le_of_lt hc'))
    linarith

/-! ### Reguli (Lemma 4.8) via Plücker coordinates -/

/-- A rank-1 `2 × 2` matrix `(c₀, c₁; c₂, c₃)` with `c ≠ 0` and `c₀ c₃ = c₁ c₂` factors as `r ⊗ s`. -/
private lemma rank_one_factor {c : Fin 4 → ℝ} (hc0 : c ≠ 0) (hdet : c 0 * c 3 = c 1 * c 2) :
    ∃ r₀ r₁ s₀ s₁ : ℝ, (r₀ ≠ 0 ∨ r₁ ≠ 0) ∧ (s₀ ≠ 0 ∨ s₁ ≠ 0) ∧
      c 0 = r₀ * s₀ ∧ c 1 = r₀ * s₁ ∧ c 2 = r₁ * s₀ ∧ c 3 = r₁ * s₁ := by
  by_cases h0 : c 0 ≠ 0
  · refine ⟨c 0, c 2, 1, c 1 / c 0, Or.inl h0, Or.inl one_ne_zero, by ring,
      by field_simp [h0], by ring, ?_⟩
    field_simp [h0]; linarith
  · push Not at h0
    by_cases h1 : c 1 ≠ 0
    · have h2 : c 2 = 0 := by
        have : c 1 * c 2 = 0 := by rw [← hdet, h0, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left h1
      exact ⟨c 1, c 3, 0, 1, Or.inl h1, Or.inr one_ne_zero, by simp [h0], by ring, by simp [h2], by ring⟩
    · push Not at h1
      by_cases h2 : c 2 ≠ 0
      · exact ⟨0, c 2, 1, c 3 / c 2, Or.inr h2, Or.inl one_ne_zero, by simp [h0], by simp [h1], by ring,
          by field_simp [h2]⟩
      · push Not at h2
        have h3 : c 3 ≠ 0 := by
          intro h3; apply hc0; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
        exact ⟨0, 1, 0, c 3, Or.inr one_ne_zero, Or.inr h3, by simp [h0], by simp [h1], by simp [h2], by ring⟩

/-- Every line inside the quadric `{v₀ v₃ = v₁ v₂}` belongs to one of its two rulings. -/
private lemma quadric_pencil_ruling {c d : Fin 4 → ℝ} (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hc : c 0 * c 3 = c 1 * c 2) (hd : d 0 * d 3 = d 1 * d 2)
    (hcd : c 0 * d 3 + d 0 * c 3 = c 1 * d 2 + d 1 * c 2) :
    (∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      a * c 0 + b * c 2 = 0 ∧ a * c 1 + b * c 3 = 0 ∧
      a * d 0 + b * d 2 = 0 ∧ a * d 1 + b * d 3 = 0) ∨
    (∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      a * c 0 + b * c 1 = 0 ∧ a * c 2 + b * c 3 = 0 ∧
      a * d 0 + b * d 1 = 0 ∧ a * d 2 + b * d 3 = 0) := by
  obtain ⟨r₀, r₁, s₀, s₁, hr, hs, hc0', hc1', hc2', hc3'⟩ := rank_one_factor hc0 hc
  obtain ⟨r₀', r₁', s₀', s₁', _, _, hd0', hd1', hd2', hd3'⟩ := rank_one_factor hd0 hd
  have hprod : (r₀ * r₁' - r₁ * r₀') * (s₀ * s₁' - s₁ * s₀') = 0 := by
    have : (r₀ * r₁' - r₁ * r₀') * (s₀ * s₁' - s₁ * s₀') =
        (c 0 * d 3 + d 0 * c 3) - (c 1 * d 2 + d 1 * c 2) := by
      rw [hc0', hc1', hc2', hc3', hd0', hd1', hd2', hd3']; ring
    linarith
  rcases mul_eq_zero.mp hprod with hr0 | hs0
  · left
    refine ⟨-r₁, r₀, by rcases hr with h | h; exact Or.inr h; exact Or.inl (neg_ne_zero.mpr h),
      ?_, ?_, ?_, ?_⟩
    · rw [hc0', hc2']; ring
    · rw [hc1', hc3']; ring
    · rw [hd0', hd2']; linear_combination s₀' * hr0
    · rw [hd1', hd3']; linear_combination s₁' * hr0
  · right
    refine ⟨-s₁, s₀, by rcases hs with h | h; exact Or.inr h; exact Or.inl (neg_ne_zero.mpr h),
      ?_, ?_, ?_, ?_⟩
    · rw [hc0', hc1']; ring
    · rw [hc2', hc3']; ring
    · rw [hd0', hd1']; linear_combination r₀' * hs0
    · rw [hd2', hd3']; linear_combination r₁' * hs0

/-- A nonzero binary quadratic form `c₀ a² + c₁ a b + c₂ b²` has at most 2 projective roots
(i.e. at most 2 pairwise non-proportional nonzero pairs `(a, b)`). -/
private lemma card_proj_roots_quad_le_two {α : Type*} (S : Finset α)
    (a b : α → ℝ) (hproj : ∀ x ∈ S, a x ≠ 0 ∨ b x ≠ 0)
    (huniq : ∀ x ∈ S, ∀ y ∈ S, a x * b y = b x * a y → x = y)
    {c₀ c₁ c₂ : ℝ} (hne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0)
    (hvan : ∀ x ∈ S, c₀ * a x ^ 2 + c₁ * a x * b x + c₂ * b x ^ 2 = 0) :
    S.card ≤ 2 := by
  classical
  -- Split into S₀ = {x ∈ S | b x = 0} (size ≤ 1) and S₁ = {x ∈ S | b x ≠ 0} (ratios t = a/b are distinct roots of c₀ t² + c₁ t + c₂)
  let S₀ := S.filter fun x => b x = 0
  let S₁ := S.filter fun x => b x ≠ 0
  have hS_eq : S = S₀ ∪ S₁ := by
    ext x; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]; tauto
  have hS₀_le : S₀.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hxS, hbx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hby⟩ := Finset.mem_filter.mp hy
    exact huniq x hxS y hyS (by simp [hbx, hby])
  -- Ratios on S₁ are injective and satisfy c₀ t² + c₁ t + c₂ = 0
  have hrat_inj : Set.InjOn (fun x => a x / b x) (S₁ : Set α) := by
    intro x hx y hy heq
    obtain ⟨hxS, hbx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hby⟩ := Finset.mem_filter.mp hy
    have hmul : a x * b y = b x * a y := by
      have := (div_eq_div_iff hbx hby).mp heq
      linarith
    exact huniq x hxS y hyS hmul
  have hrat_root : ∀ x ∈ S₁, c₀ * (a x / b x) ^ 2 + c₁ * (a x / b x) + c₂ = 0 := by
    intro x hx
    obtain ⟨hxS, hbx⟩ := Finset.mem_filter.mp hx
    have hv := hvan x hxS
    field_simp [hbx]
    linarith
  by_cases hc0 : c₀ = 0
  · -- c₁ t + c₂ = 0 has at most 1 root on S₁ (if c₁ ≠ 0) or 0 roots (if c₁ = 0, c₂ ≠ 0)
    have hS₁_le : S₁.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have rx := hrat_root x hx; have ry := hrat_root y hy
      rw [hc0, zero_mul, zero_add] at rx ry
      by_cases hc1 : c₁ = 0
      · exfalso
        have hc2 : c₂ ≠ 0 := by rcases hne with h | h | h <;> tauto
        rw [hc1, zero_mul, zero_add] at rx
        exact hc2 rx
      · have heq : a x / b x = a y / b y := by
          have : c₁ * (a x / b x - a y / b y) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc1)
        exact hrat_inj hx hy heq
    calc S.card = (S₀ ∪ S₁).card := by rw [hS_eq]
      _ ≤ S₀.card + S₁.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add hS₀_le hS₁_le
      _ = 2 := by norm_num
  · -- c₀ ≠ 0: then S₀ = ∅ (if b x = 0 then a x ≠ 0 and c₀ (a x)² = 0, impossible!)
    have hS₀_emp : S₀ = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hbx
      have hv := hvan x hx
      rw [hbx] at hv
      have hax : a x ≠ 0 := (hproj x hx).resolve_right (not_not.mpr hbx)
      have : c₀ * a x ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).elim hc0 (fun h => hax (sq_eq_zero_iff.mp h))
    -- And a quadratic c₀ t² + c₁ t + c₂ = 0 with c₀ ≠ 0 has at most 2 real roots!
    have hS₁_le : S₁.card ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hgt
      rw [Finset.card_eq_three] at hT3
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hT3
      have hx : x ∈ S₁ := hTsub (by simp)
      have hy : y ∈ S₁ := hTsub (by simp)
      have hz : z ∈ S₁ := hTsub (by simp)
      set tx := a x / b x; set ty := a y / b y; set tz := a z / b z
      have htxy : tx ≠ ty := fun h => hxy (hrat_inj hx hy h)
      have htxz : tx ≠ tz := fun h => hxz (hrat_inj hx hz h)
      have htyz : ty ≠ tz := fun h => hyz (hrat_inj hy hz h)
      have rx := hrat_root x hx; have ry := hrat_root y hy; have rz := hrat_root z hz
      have h1 : (tx - ty) * (c₀ * (tx + ty) + c₁) = 0 := by linear_combination rx - ry
      have h2 : (tx - tz) * (c₀ * (tx + tz) + c₁) = 0 := by linear_combination rx - rz
      have e1 : c₀ * (tx + ty) + c₁ = 0 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr htxy)
      have e2 : c₀ * (tx + tz) + c₁ = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr htxz)
      have e3 : c₀ * (ty - tz) = 0 := by linear_combination e1 - e2
      exact (mul_eq_zero.mp e3).elim hc0 (sub_ne_zero.mpr htyz)
    rw [hS_eq, hS₀_emp, Finset.empty_union]
    exact hS₁_le

/-- Counting lines of `X × X` in Ruling 1 of a `GL(4, ℝ)` quadric `{v₀ v₃ = v₁ v₂}`:
at most `2 * max (maxOnConic X) 2`. -/
private lemma card_ruling1_le (X : Finset ℝ²) (M : Matrix.GeneralLinearGroup (Fin 4) ℝ) :
    (by classical exact ((X ×ˢ X).filter fun pq =>
      let c := M.val.mulVec ![esBase pq.1 pq.2 0, esBase pq.1 pq.2 1, 0, 1]
      let d := M.val.mulVec ![esDir pq.1 pq.2 0, esDir pq.1 pq.2 1, 1, 0]
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
        a * c 0 + b * c 2 = 0 ∧ a * c 1 + b * c 3 = 0 ∧
        a * d 0 + b * d 2 = 0 ∧ a * d 1 + b * d 3 = 0).card) ≤ 2 * max (maxOnConic X) 2 := by
  classical
  let Λ := (X ×ˢ X).filter fun pq =>
    let c := M.val.mulVec ![esBase pq.1 pq.2 0, esBase pq.1 pq.2 1, 0, 1]
    let d := M.val.mulVec ![esDir pq.1 pq.2 0, esDir pq.1 pq.2 1, 1, 0]
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      a * c 0 + b * c 2 = 0 ∧ a * c 1 + b * c 3 = 0 ∧
      a * d 0 + b * d 2 = 0 ∧ a * d 1 + b * d 3 = 0
  change Λ.card ≤ 2 * max (maxOnConic X) 2
  by_cases hΛ2 : Λ.card ≤ 1
  · omega
  push Not at hΛ2
  -- Define the Plücker binary quadratic forms from Minv = M⁻¹
  let N : Matrix (Fin 4) (Fin 4) ℝ := (M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℝ).val
  have hNM : N * M.val = 1 := M.inv_mul
  have hMN : M.val * N = 1 := M.mul_inv
  -- For (a, b), u₁(a,b) = N *ᵥ ![b, 0, -a, 0] and u₂(a,b) = N *ᵥ ![0, b, 0, -a]
  -- Minor Δ_{i,j}(a, b) = u₁ i * u₂ j - u₁ j * u₂ i is a binary quadratic form in (a, b):
  -- u₁ i = b * N i 0 - a * N i 2,  u₂ j = b * N j 1 - a * N j 3
  -- So Δ_{i,j}(a,b) = a² * (N i 2 * N j 3 - N j 2 * N i 3)
  --                 + ab * (-(N i 2 * N j 1 + N i 0 * N j 3) + (N j 2 * N i 1 + N j 0 * N i 3))
  --                 + b² * (N i 0 * N j 1 - N j 0 * N i 1)
  let mC0 (i j : Fin 4) : ℝ := N i 2 * N j 3 - N j 2 * N i 3
  let mC1 (i j : Fin 4) : ℝ := -(N i 2 * N j 1 + N i 0 * N j 3) + (N j 2 * N i 1 + N j 0 * N i 3)
  let mC2 (i j : Fin 4) : ℝ := N i 0 * N j 1 - N j 0 * N i 1
  let minor (i j : Fin 4) (a b : ℝ) : ℝ :=
    mC0 i j * a ^ 2 + mC1 i j * a * b + mC2 i j * b ^ 2
  have hminor_eq : ∀ (i j : Fin 4) (a b : ℝ),
      minor i j a b =
        (N.mulVec ![b, 0, -a, 0] i) * (N.mulVec ![0, b, 0, -a] j) -
        (N.mulVec ![b, 0, -a, 0] j) * (N.mulVec ![0, b, 0, -a] i) := by
    intro i j a b
    simp [minor, mC0, mC1, mC2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  -- Coeffs of P₁, P₂, Q₁, Q₂, P₃
  -- P₁ = Δ_{0,2} - Δ_{3,1}, P₂ = Δ_{1,2} + Δ_{3,0}, P₃ = Δ_{3,2}
  -- Q₁ = Δ_{0,2} + Δ_{3,1}, Q₂ = Δ_{1,2} - Δ_{3,0}
  let qfEval (v : Fin 3 → ℝ) (a b : ℝ) : ℝ := v 0 * a ^ 2 + v 1 * a * b + v 2 * b ^ 2
  let coeffP₁ : Fin 3 → ℝ := ![mC0 0 2 - mC0 3 1, mC1 0 2 - mC1 3 1, mC2 0 2 - mC2 3 1]
  let coeffP₂ : Fin 3 → ℝ := ![mC0 1 2 + mC0 3 0, mC1 1 2 + mC1 3 0, mC2 1 2 + mC2 3 0]
  let coeffP₃ : Fin 3 → ℝ := ![mC0 3 2, mC1 3 2, mC2 3 2]
  let coeffQ₁ : Fin 3 → ℝ := ![mC0 0 2 + mC0 3 1, mC1 0 2 + mC1 3 1, mC2 0 2 + mC2 3 1]
  let coeffQ₂ : Fin 3 → ℝ := ![mC0 1 2 - mC0 3 0, mC1 1 2 - mC1 3 0, mC2 1 2 - mC2 3 0]
  -- Extract parameters (a_pq, b_pq) for each pq ∈ Λ
  have hparam : ∀ pq ∈ Λ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      qfEval coeffP₃ a b ≠ 0 ∧
      pq.1 0 * qfEval coeffP₃ a b = qfEval coeffP₁ a b ∧
      pq.1 1 * qfEval coeffP₃ a b = qfEval coeffP₂ a b ∧
      pq.2 0 * qfEval coeffP₃ a b = qfEval coeffQ₁ a b ∧
      pq.2 1 * qfEval coeffP₃ a b = qfEval coeffQ₂ a b := by
    intro pq hpq
    obtain ⟨_, a, b, hab, hc02, hc13, hd02, hd13⟩ := Finset.mem_filter.mp hpq
    set b₄ : Fin 4 → ℝ := ![esBase pq.1 pq.2 0, esBase pq.1 pq.2 1, 0, 1]
    set d₄ : Fin 4 → ℝ := ![esDir pq.1 pq.2 0, esDir pq.1 pq.2 1, 1, 0]
    set c := M.val.mulVec b₄
    set d := M.val.mulVec d₄
    set u₁ := N.mulVec ![b, 0, -a, 0]
    set u₂ := N.mulVec ![0, b, 0, -a]
    -- Show b₄ and d₄ are linear combinations of u₁ and u₂:
    -- First c = α₁ ![b,0,-a,0] + α₂ ![0,b,0,-a] and d = β₁ ![b,0,-a,0] + β₂ ![0,b,0,-a]!
    have hlin : ∃ α₁ α₂ β₁ β₂ : ℝ,
        b₄ = α₁ • u₁ + α₂ • u₂ ∧ d₄ = β₁ • u₁ + β₂ • u₂ := by
      have hdecomp : ∀ w : Fin 4 → ℝ, a * w 0 + b * w 2 = 0 → a * w 1 + b * w 3 = 0 →
          ∃ s t : ℝ, w = s • ![b, 0, -a, 0] + t • ![0, b, 0, -a] := by
        intro w hw1 hw2
        by_cases hb : b ≠ 0
        · refine ⟨w 0 / b, w 1 / b, ?_⟩
          ext i; fin_cases i
          · simp; field_simp [hb]
          · simp; field_simp [hb]
          · simp; field_simp [hb]; linarith
          · simp; field_simp [hb]; linarith
        · push Not at hb
          have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
          have hw0 : w 0 = 0 := by rw [hb, zero_mul, add_zero] at hw1; exact (mul_eq_zero.mp hw1).resolve_left ha
          have hw1' : w 1 = 0 := by rw [hb, zero_mul, add_zero] at hw2; exact (mul_eq_zero.mp hw2).resolve_left ha
          refine ⟨-w 2 / a, -w 3 / a, ?_⟩
          ext i; fin_cases i
          · simp [hb, hw0]
          · simp [hb, hw1']
          · simp; field_simp [ha]
          · simp; field_simp [ha]
      obtain ⟨α₁, α₂, hc_eq⟩ := hdecomp c hc02 hc13
      obtain ⟨β₁, β₂, hd_eq⟩ := hdecomp d hd02 hd13
      refine ⟨α₁, α₂, β₁, β₂, ?_, ?_⟩
      · have hb4_eq : b₄ = N.mulVec c := by
          simp only [c, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
        rw [hb4_eq, hc_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      · have hd4_eq : d₄ = N.mulVec d := by
          simp only [d, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
        rw [hd4_eq, hd_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    obtain ⟨α₁, α₂, β₁, β₂, hb4_lin, hd4_lin⟩ := hlin
    -- Compute minors: Δ_{i,j}(b₄, d₄) = (α₁ β₂ - α₂ β₁) * Δ_{i,j}(u₁, u₂)
    set detAB : ℝ := α₁ * β₂ - α₂ * β₁
    have hminor_scale : ∀ i j : Fin 4,
        b₄ i * d₄ j - b₄ j * d₄ i = detAB * minor i j a b := by
      intro i j
      rw [hminor_eq, hb4_lin, hd4_lin]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, detAB, u₁, u₂]
      ring
    -- At (i, j) = (3, 2): b₄ 3 * d₄ 2 - b₄ 2 * d₄ 3 = 1 * 1 - 0 * 0 = 1 = detAB * minor 3 2 a b!
    have h32 : 1 = detAB * minor 3 2 a b := by
      have := hminor_scale 3 2
      simpa [b₄, d₄] using this
    have hdet_ne : detAB ≠ 0 := fun h => by rw [h, zero_mul] at h32; norm_num at h32
    have hP3_ne : minor 3 2 a b ≠ 0 := fun h => by rw [h, mul_zero] at h32; norm_num at h32
    have h02 := hminor_scale 0 2
    have h12 := hminor_scale 1 2
    have h30 := hminor_scale 3 0
    have h31 := hminor_scale 3 1
    simp [b₄, d₄, esBase, esDir] at h02 h12 h30 h31
    have hqfP3 : qfEval coeffP₃ a b = minor 3 2 a b := by
      simp [qfEval, coeffP₃, minor]
    have hqfP1 : qfEval coeffP₁ a b = minor 0 2 a b - minor 3 1 a b := by
      simp [qfEval, coeffP₁, minor]; ring
    have hqfP2 : qfEval coeffP₂ a b = minor 1 2 a b + minor 3 0 a b := by
      simp [qfEval, coeffP₂, minor]; ring
    have hqfQ1 : qfEval coeffQ₁ a b = minor 0 2 a b + minor 3 1 a b := by
      simp [qfEval, coeffQ₁, minor]; ring
    have hqfQ2 : qfEval coeffQ₂ a b = minor 1 2 a b - minor 3 0 a b := by
      simp [qfEval, coeffQ₂, minor]; ring
    refine ⟨a, b, hab, hqfP3 ▸ hP3_ne, ?_, ?_, ?_, ?_⟩
    · apply mul_left_cancel₀ hdet_ne
      rw [hqfP3, hqfP1]; linear_combination pq.1 0 * h32.symm + h02 - h31
    · apply mul_left_cancel₀ hdet_ne
      rw [hqfP3, hqfP2]; linear_combination pq.1 1 * h32.symm + h12 + h30
    · apply mul_left_cancel₀ hdet_ne
      rw [hqfP3, hqfQ1]; linear_combination pq.2 0 * h32.symm + h02 + h31
    · apply mul_left_cancel₀ hdet_ne
      rw [hqfP3, hqfQ2]; linear_combination pq.2 1 * h32.symm + h12 - h30
  -- Choose (a_pq, b_pq) for each pq ∈ Λ
  let aF : ℝ² × ℝ² → ℝ := fun pq => if h : pq ∈ Λ then (hparam pq h).choose else 0
  let bF : ℝ² × ℝ² → ℝ := fun pq => if h : pq ∈ Λ then (hparam pq h).choose_spec.choose else 0
  have hspec : ∀ pq ∈ Λ, (aF pq ≠ 0 ∨ bF pq ≠ 0) ∧
      qfEval coeffP₃ (aF pq) (bF pq) ≠ 0 ∧
      pq.1 0 * qfEval coeffP₃ (aF pq) (bF pq) = qfEval coeffP₁ (aF pq) (bF pq) ∧
      pq.1 1 * qfEval coeffP₃ (aF pq) (bF pq) = qfEval coeffP₂ (aF pq) (bF pq) ∧
      pq.2 0 * qfEval coeffP₃ (aF pq) (bF pq) = qfEval coeffQ₁ (aF pq) (bF pq) ∧
      pq.2 1 * qfEval coeffP₃ (aF pq) (bF pq) = qfEval coeffQ₂ (aF pq) (bF pq) := by
    intro pq hpq
    simp only [aF, bF, hpq, ↓reduceDIte]
    exact (hparam pq hpq).choose_spec.choose_spec
  -- Distinct pq ∈ Λ give pairwise non-proportional (aF pq, bF pq)
  have hproj_uniq : ∀ x ∈ Λ, ∀ y ∈ Λ, aF x * bF y = bF x * aF y → x = y := by
    intro x hx y hy hprop
    have hsx := hspec x hx
    have hsy := hspec y hy
    -- Proportional nonzero pairs (a_x, b_x) = t (a_y, b_y) with t ≠ 0 give same ratios P_i/P_3 and Q_i/P_3!
    have hex_t : ∃ t : ℝ, t ≠ 0 ∧ aF x = t * aF y ∧ bF x = t * bF y := by
      rcases hsy.1 with hay | hby
      · refine ⟨aF x / aF y, ?_, by field_simp [hay], ?_⟩
        · intro h0
          have hax0 : aF x = 0 := (div_eq_zero_iff.mp h0).resolve_right hay
          rw [hax0, zero_mul] at hprop
          have hbx0 : bF x = 0 := (mul_eq_zero.mp hprop.symm).resolve_right hay
          exact hsx.1.elim (fun h => h hax0) (fun h => h hbx0)
        · field_simp [hay]; linarith
      · refine ⟨bF x / bF y, ?_, ?_, by field_simp [hby]⟩
        · intro h0
          have hbx0 : bF x = 0 := (div_eq_zero_iff.mp h0).resolve_right hby
          rw [hbx0, zero_mul] at hprop
          have hax0 : aF x = 0 := (mul_eq_zero.mp hprop).resolve_right hby
          exact hsx.1.elim (fun h => h hax0) (fun h => h hbx0)
        · field_simp [hby]; linarith
    obtain ⟨t, ht0, hat, hbt⟩ := hex_t
    have hscale_qf : ∀ v : Fin 3 → ℝ, qfEval v (aF x) (bF x) = t ^ 2 * qfEval v (aF y) (bF y) := by
      intro v; simp only [qfEval, hat, hbt]; ring
    have hden_ne : t ^ 2 * qfEval coeffP₃ (aF y) (bF y) ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0) hsy.2.1
    have hp0 : x.1 0 = y.1 0 := by
      have e1 := hsx.2.2.1; rw [hscale_qf coeffP₃, hscale_qf coeffP₁, ← hsy.2.2.1] at e1
      exact mul_right_cancel₀ hden_ne (by linarith)
    have hp1 : x.1 1 = y.1 1 := by
      have e1 := hsx.2.2.2.1; rw [hscale_qf coeffP₃, hscale_qf coeffP₂, ← hsy.2.2.2.1] at e1
      exact mul_right_cancel₀ hden_ne (by linarith)
    have hq0 : x.2 0 = y.2 0 := by
      have e1 := hsx.2.2.2.2.1; rw [hscale_qf coeffP₃, hscale_qf coeffQ₁, ← hsy.2.2.2.2.1] at e1
      exact mul_right_cancel₀ hden_ne (by linarith)
    have hq1 : x.2 1 = y.2 1 := by
      have e1 := hsx.2.2.2.2.2; rw [hscale_qf coeffP₃, hscale_qf coeffQ₂, ← hsy.2.2.2.2.2] at e1
      exact mul_right_cancel₀ hden_ne (by linarith)
    exact Prod.ext (by ext i; fin_cases i <;> assumption) (by ext i; fin_cases i <;> assumption)
  -- Helper: given a coordinate map π : ℝ² × ℝ² → ℝ² with quadratic parametrization (C₁, C₂, C₃)
  -- that is NOT constant on Λ, prove Λ.card ≤ 2 * maxOnConic X!
  have hnonconst_bound : ∀ (π : ℝ² × ℝ² → ℝ²) (C₁ C₂ : Fin 3 → ℝ),
      (∀ pq ∈ Λ, π pq ∈ X) →
      (∀ pq ∈ Λ, π pq 0 * qfEval coeffP₃ (aF pq) (bF pq) = qfEval C₁ (aF pq) (bF pq) ∧
                 π pq 1 * qfEval coeffP₃ (aF pq) (bF pq) = qfEval C₂ (aF pq) (bF pq)) →
      (∃ x ∈ Λ, ∃ y ∈ Λ, π x ≠ π y) →
      Λ.card ≤ 2 * maxOnConic X := by
    intro π C₁ C₂ hπX hπeq ⟨x₀, hx₀, y₀, hy₀, hπne⟩
    -- 1. Every fiber {pq ∈ Λ | π pq = p₀} has cardinality ≤ 2!
    have hfiber_le : ∀ p₀ ∈ Λ.image π, (Λ.filter fun pq => π pq = p₀).card ≤ 2 := by
      intro p₀ _
      -- Either C₁ - p₀ 0 • coeffP₃ ≠ 0 OR C₂ - p₀ 1 • coeffP₃ ≠ 0!
      by_cases h1 : C₁ - p₀ 0 • coeffP₃ ≠ 0
      · have hne : (C₁ 0 - p₀ 0 * coeffP₃ 0) ≠ 0 ∨ (C₁ 1 - p₀ 0 * coeffP₃ 1) ≠ 0 ∨
            (C₁ 2 - p₀ 0 * coeffP₃ 2) ≠ 0 := by
          by_contra hall; push Not at hall
          apply h1; ext i; fin_cases i <;> simp [hall]
        refine card_proj_roots_quad_le_two (Λ.filter fun pq => π pq = p₀) aF bF
          (fun pq hpq => (hspec pq (Finset.mem_filter.mp hpq).1).1)
          (fun x hx y hy => hproj_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
          hne (fun pq hpq => ?_)
        obtain ⟨hpqΛ, hπp₀⟩ := Finset.mem_filter.mp hpq
        have heq := (hπeq pq hpqΛ).1
        rw [hπp₀] at heq
        simp only [qfEval] at heq
        linarith
      · push Not at h1
        have h2 : C₂ - p₀ 1 • coeffP₃ ≠ 0 := by
          intro h2
          -- If BOTH C₁ = p₀ 0 • coeffP₃ and C₂ = p₀ 1 • coeffP₃, then π pq = p₀ for ALL pq ∈ Λ!
          have hall_eq : ∀ pq ∈ Λ, π pq = p₀ := by
            intro pq hpq
            have heq := hπeq pq hpq
            have hP3 := (hspec pq hpq).2.1
            have hc1 : C₁ = p₀ 0 • coeffP₃ := sub_eq_zero.mp h1
            have hc2 : C₂ = p₀ 1 • coeffP₃ := sub_eq_zero.mp h2
            have he1 : qfEval C₁ (aF pq) (bF pq) = p₀ 0 * qfEval coeffP₃ (aF pq) (bF pq) := by
              rw [hc1]; simp only [qfEval, Pi.smul_apply, smul_eq_mul]; ring
            have he2 : qfEval C₂ (aF pq) (bF pq) = p₀ 1 * qfEval coeffP₃ (aF pq) (bF pq) := by
              rw [hc2]; simp only [qfEval, Pi.smul_apply, smul_eq_mul]; ring
            have h0 : π pq 0 = p₀ 0 := mul_right_cancel₀ hP3 (heq.1.trans he1)
            have h1' : π pq 1 = p₀ 1 := mul_right_cancel₀ hP3 (heq.2.trans he2)
            ext i; fin_cases i <;> assumption
          exact hπne ((hall_eq x₀ hx₀).trans (hall_eq y₀ hy₀).symm)
        have hne : (C₂ 0 - p₀ 1 * coeffP₃ 0) ≠ 0 ∨ (C₂ 1 - p₀ 1 * coeffP₃ 1) ≠ 0 ∨
            (C₂ 2 - p₀ 1 * coeffP₃ 2) ≠ 0 := by
          by_contra hall; push Not at hall
          apply h2; ext i; fin_cases i <;> simp [hall]
        refine card_proj_roots_quad_le_two (Λ.filter fun pq => π pq = p₀) aF bF
          (fun pq hpq => (hspec pq (Finset.mem_filter.mp hpq).1).1)
          (fun x hx y hy => hproj_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
          hne (fun pq hpq => ?_)
        obtain ⟨hpqΛ, hπp₀⟩ := Finset.mem_filter.mp hpq
        have heq := (hπeq pq hpqΛ).2
        rw [hπp₀] at heq
        simp only [qfEval] at heq
        linarith
    -- 2. All points in Λ.image π lie on Z(f) for a nonzero polynomial f of degree ≤ 2!
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![C₁, C₂, coeffP₃]
    have hex_poly : ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ 2 ∧
        ∀ pq ∈ Λ, π pq ∈ polyZeroSet f := by
      by_cases hdet : A.det = 0
      · -- Singular 3×3 matrix: nontrivial linear relation α C₁ + β C₂ + γ coeffP₃ = 0
        have hker : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ Matrix.vecMul w A = 0 := by
          have hdetT : A.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdet
          obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
          exact ⟨w, hw0, by rwa [← Matrix.mulVec_transpose]⟩
        obtain ⟨w, hw0, hwA⟩ := hker
        let f : MvPolynomial (Fin 2) ℝ :=
          MvPolynomial.C (w 0) * MvPolynomial.X 0 + MvPolynomial.C (w 1) * MvPolynomial.X 1 +
            MvPolynomial.C (w 2)
        have hf_deg : f.totalDegree ≤ 2 := by
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
          · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
        have hf_ne0 : f ≠ 0 := by
          intro hf0
          apply hw0
          have e0 := congrArg (MvPolynomial.eval ![0, 0]) hf0
          have e1 := congrArg (MvPolynomial.eval ![1, 0]) hf0
          have e2 := congrArg (MvPolynomial.eval ![0, 1]) hf0
          simp [f] at e0 e1 e2
          ext i; fin_cases i <;> simp <;> linarith
        refine ⟨f, hf_ne0, hf_deg, fun pq hpq => ?_⟩
        show MvPolynomial.eval (fun i => π pq i) f = 0
        simp only [f, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        have hP3 := (hspec pq hpq).2.1
        have heq := hπeq pq hpq
        apply mul_right_cancel₀ hP3
        rw [zero_mul]
        have hcomb : (w 0 * π pq 0 + w 1 * π pq 1 + w 2) * qfEval coeffP₃ (aF pq) (bF pq) =
            w 0 * qfEval C₁ (aF pq) (bF pq) + w 1 * qfEval C₂ (aF pq) (bF pq) +
              w 2 * qfEval coeffP₃ (aF pq) (bF pq) := by
          linear_combination w 0 * heq.1 + w 1 * heq.2
        rw [hcomb]
        have hcol : ∀ j : Fin 3, w 0 * C₁ j + w 1 * C₂ j + w 2 * coeffP₃ j = 0 := by
          intro j
          have := congrFun hwA j
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, A] using this
        have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2
        simp only [qfEval]
        linear_combination (aF pq) ^ 2 * hc0 + (aF pq * bF pq) * hc1 + (bF pq) ^ 2 * hc2
      · -- Nonsingular 3×3 matrix: invert A to express (a², ab, b²) as linear forms (L₀, L₁, L₂) in (P₁, P₂, P₃)
        let B : Matrix (Fin 3) (Fin 3) ℝ := A⁻¹
        have hBA : B * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
        have hAB : A * B = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
        -- For row r of B, L_r(x, y) = B r 0 * x + B r 1 * y + B r 2
        let L (r : Fin 3) : MvPolynomial (Fin 2) ℝ :=
          MvPolynomial.C (B r 0) * MvPolynomial.X 0 + MvPolynomial.C (B r 1) * MvPolynomial.X 1 +
            MvPolynomial.C (B r 2)
        let f : MvPolynomial (Fin 2) ℝ := L 1 ^ 2 - L 0 * L 2
        have hL_deg : ∀ r : Fin 3, (L r).totalDegree ≤ 1 := by
          intro r
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
          · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
        have hf_deg : f.totalDegree ≤ 2 := by
          refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
          · rw [sq]; exact le_trans (MvPolynomial.totalDegree_mul _ _) (by linarith [hL_deg 1])
          · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by linarith [hL_deg 0, hL_deg 2])
        have hf_ne0 : f ≠ 0 := by
          -- Pick a vector u = A *ᵥ ![1, 0, 0] or ![0, 1, 0] with u 2 ≠ 0?
          -- Wait: if f = 0, then for ALL (x, y) ∈ ℝ², (B *ᵥ ![x, y, 1]) 1 ^ 2 = (B *ᵥ ![x, y, 1]) 0 * (B *ᵥ ![x, y, 1]) 2!
          -- By homogeneity, for ALL v ∈ ℝ³ with v 2 ≠ 0, (B *ᵥ v) 1 ^ 2 = (B *ᵥ v) 0 * (B *ᵥ v) 2!
          -- Take w = ![0, 1, 0] (has w 1 ^ 2 = 1 ≠ 0 = w 0 * w 2). If (A *ᵥ w) 2 ≠ 0, plug v = (A *ᵥ w) / (A *ᵥ w) 2!
          -- In general, for small ε ≠ 0, take w(t) = ![1, t, 0] or ![0, 1, t]: since A is invertible, A *ᵥ w cannot have 3rd coord identically 0 on all of ℝ³!
          -- Pick u₀ with (A *ᵥ u₀) 2 = 1. For t ∈ ℝ, let w(t) = u₀ + t • ![0, 1, 0].
          -- Wait: even simpler! For u₁ = ![0, 1, 0] and u₂ = ![1, 0, 0] and u₃ = ![0, 0, 1]:
          -- Since A is invertible, its 3rd row (A 2 0, A 2 1, A 2 2) ≠ 0!
          -- Pick some w = ![w₀, w₁, w₂] with (A *ᵥ w) 2 ≠ 0 AND w₁² ≠ w₀ w₂!
          -- Easy: test (0, 1, 0), (1, 1, 0), (0, 1, 1), (1, 0, 0) — wait:
          -- (0, 1, 0) has w₁² - w₀ w₂ = 1 ≠ 0.
          -- (1, 1, 0) has w₁² - w₀ w₂ = 1 ≠ 0.
          -- (0, 1, 1) has w₁² - w₀ w₂ = 1 ≠ 0.
          -- And these three vectors span ℝ³! So A's 3rd row cannot be orthogonal to all three!
          intro hf0
          have hvan_all : ∀ x y : ℝ,
              (B 1 0 * x + B 1 1 * y + B 1 2) ^ 2 =
              (B 0 0 * x + B 0 1 * y + B 0 2) * (B 2 0 * x + B 2 1 * y + B 2 2) := by
            intro x y
            have := congrArg (MvPolynomial.eval ![x, y]) hf0
            simp only [f, L, map_sub, map_pow, map_mul, map_add, MvPolynomial.eval_C,
              MvPolynomial.eval_X, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at this
            linarith
          have htest : ∀ w : Fin 3 → ℝ, (A.mulVec w) 2 ≠ 0 → w 1 ^ 2 = w 0 * w 2 := by
            intro w hw2
            set v := A.mulVec w
            have hBv : B.mulVec v = w := by simp [v, Matrix.mulVec_mulVec, hBA]
            have hv := hvan_all (v 0 / v 2) (v 1 / v 2)
            have hrow : ∀ r : Fin 3, B r 0 * (v 0 / v 2) + B r 1 * (v 1 / v 2) + B r 2 = w r / v 2 := by
              intro r
              have hr := congrFun hBv r
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr
              field_simp [hw2]
              linarith
            rw [hrow 1, hrow 0, hrow 2] at hv
            have h2sq : (v 2) ^ 2 ≠ 0 := pow_ne_zero 2 hw2
            have := congrArg (· * (v 2) ^ 2) hv
            field_simp [hw2] at this
            linarith
          have hA2_ne : A 2 0 ≠ 0 ∨ A 2 1 ≠ 0 ∨ A 2 2 ≠ 0 := by
            by_contra hall; push Not at hall
            apply hdet
            rw [Matrix.det_fin_three]
            simp [hall]
          have h1 : (A.mulVec ![0, 1, 0]) 2 = 0 := by
            by_contra hne; have := htest ![0, 1, 0] hne; norm_num at this
          have h2 : (A.mulVec ![1, 1, 0]) 2 = 0 := by
            by_contra hne; have := htest ![1, 1, 0] hne; norm_num at this
          have h3 : (A.mulVec ![0, 1, 1]) 2 = 0 := by
            by_contra hne; have := htest ![0, 1, 1] hne; norm_num at this
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2 h3
          rcases hA2_ne with h | h | h <;> exact h (by linarith)
        refine ⟨f, hf_ne0, hf_deg, fun pq hpq => ?_⟩
        show MvPolynomial.eval (fun i => π pq i) f = 0
        have hP3 := (hspec pq hpq).2.1
        have heq := hπeq pq hpq
        set p3 := qfEval coeffP₃ (aF pq) (bF pq)
        set qvec : Fin 3 → ℝ := ![(aF pq) ^ 2, aF pq * bF pq, (bF pq) ^ 2]
        have hAq : A.mulVec qvec = ![π pq 0 * p3, π pq 1 * p3, p3] := by
          ext i; fin_cases i
          · simpa [A, qvec, qfEval, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_assoc] using heq.1.symm
          · simpa [A, qvec, qfEval, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_assoc] using heq.2.symm
          · simp [A, qvec, qfEval, p3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_assoc]
        have hBvec : B.mulVec ![π pq 0, π pq 1, 1] = p3⁻¹ • qvec := by
          have h1 : B.mulVec (A.mulVec qvec) = qvec := by simp [Matrix.mulVec_mulVec, hBA]
          rw [hAq] at h1
          have h2 : ![π pq 0 * p3, π pq 1 * p3, p3] = p3 • ![π pq 0, π pq 1, 1] := by
            ext i; fin_cases i <;> simp <;> ring
          rw [h2, Matrix.mulVec_smul] at h1
          calc B.mulVec ![π pq 0, π pq 1, 1]
              = p3⁻¹ • (p3 • B.mulVec ![π pq 0, π pq 1, 1]) := by rw [inv_smul_smul₀ hP3]
            _ = p3⁻¹ • qvec := by rw [h1]
        have hL_eval : ∀ r : Fin 3, MvPolynomial.eval (fun i => π pq i) (L r) = p3⁻¹ * qvec r := by
          intro r
          have hr := congrFun hBvec r
          simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr ⊢
          linarith
        simp only [f, map_sub, map_pow, map_mul, hL_eval]
        simp [qvec]
        ring
    obtain ⟨f, hf0, hfdeg, hfon⟩ := hex_poly
    -- 3. Combine fiber bound (≤ 2) with image size (≤ maxOnConic X)
    have himg_le : (Λ.image π).card ≤ maxOnConic X := by
      have hsub : Λ.image π ⊆ X.filter fun p => p ∈ polyZeroSet f := by
        intro p hp
        obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨hπX pq hpq, hfon pq hpq⟩
      have hcard_le := Finset.card_le_card hsub
      have hle_sup : (X.filter fun p => p ∈ polyZeroSet f).card ≤ maxOnConic X := by
        unfold maxOnConic
        apply le_csSup
        · exact ⟨X.card, by rintro m ⟨g, _, _, rfl⟩; exact Finset.card_filter_le _ _⟩
        · exact ⟨f, hf0, hfdeg, rfl⟩
      exact le_trans hcard_le hle_sup
    calc Λ.card
        = ∑ p₀ ∈ Λ.image π, (Λ.filter fun pq => π pq = p₀).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext pq
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
            constructor
            · intro h; exact ⟨π pq, ⟨pq, h, rfl⟩, h, rfl⟩
            · rintro ⟨_, _, h, _⟩; exact h
          · intro a _ b _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro pq h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ ≤ ∑ _p₀ ∈ Λ.image π, 2 := Finset.sum_le_sum hfiber_le
      _ = 2 * (Λ.image π).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * maxOnConic X := Nat.mul_le_mul_left 2 himg_le
  -- Since Λ.card ≥ 2, obtain two distinct elements x₀, y₀ ∈ Λ; they differ in either .1 or .2!
  obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := Finset.one_lt_card.mp hΛ2
  by_cases hfst : x₀.1 ≠ y₀.1
  · have hle := hnonconst_bound Prod.fst coeffP₁ coeffP₂
      (fun pq hpq => (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1)
      (fun pq hpq => ⟨(hspec pq hpq).2.2.1, (hspec pq hpq).2.2.2.1⟩)
      ⟨x₀, hx₀, y₀, hy₀, hfst⟩
    exact le_trans hle (Nat.mul_le_mul_left 2 (le_max_left _ _))
  · push Not at hfst
    have hsnd : x₀.2 ≠ y₀.2 := fun h => hne (Prod.ext hfst h)
    have hle := hnonconst_bound Prod.snd coeffQ₁ coeffQ₂
      (fun pq hpq => (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2)
      (fun pq hpq => ⟨(hspec pq hpq).2.2.2.2.1, (hspec pq hpq).2.2.2.2.2⟩)
      ⟨x₀, hx₀, y₀, hy₀, hsnd⟩
    exact le_trans hle (Nat.mul_le_mul_left 2 (le_max_left _ _))

/-- Lemma 4.8 (reguli): every regulus contains at most `4 * max (maxOnConic X) 2` of the lines `esLine p q`. -/
lemma lem_regulus (X : Finset ℝ²) {R : Set (Fin 3 → ℝ)} (hR : IsRegulus R) :
    (by classical exact ((X ×ˢ X).filter fun pq =>
      (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ R).card) ≤ 4 * max (maxOnConic X) 2 := by
  classical
  obtain ⟨M, rfl⟩ := hR
  -- Swap matrix exchanging coordinates 1 and 2 of Fin 4
  let sw : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let Psw : Matrix.GeneralLinearGroup (Fin 4) ℝ :=
    { val := Matrix.of fun i j => if sw i = j then (1 : ℝ) else 0
      inv := Matrix.of fun i j => if sw i = j then (1 : ℝ) else 0
      val_inv := by
        ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four, sw, Equiv.swap_apply_def]
        fin_cases i <;> fin_cases j <;> simp
      inv_val := by
        ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four, sw, Equiv.swap_apply_def]
        fin_cases i <;> fin_cases j <;> simp }
  let M₂ : Matrix.GeneralLinearGroup (Fin 4) ℝ := Psw * M
  have hM₂_vec : ∀ v : Fin 4 → ℝ,
      (M₂.val.mulVec v 0 = M.val.mulVec v 0) ∧
      (M₂.val.mulVec v 1 = M.val.mulVec v 2) ∧
      (M₂.val.mulVec v 2 = M.val.mulVec v 1) ∧
      (M₂.val.mulVec v 3 = M.val.mulVec v 3) := by
    intro v
    have hmul : M₂.val.mulVec v = Psw.val.mulVec (M.val.mulVec v) := by
      simp [M₂, Matrix.mulVec_mulVec]
    rw [hmul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Psw, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sw, Equiv.swap_apply_def]
  -- Any pq with esLine pq.1 pq.2 ⊆ R belongs to Ruling 1 of M OR Ruling 1 of M₂!
  let R1 (G : Matrix.GeneralLinearGroup (Fin 4) ℝ) := (X ×ˢ X).filter fun pq =>
    let c := G.val.mulVec ![esBase pq.1 pq.2 0, esBase pq.1 pq.2 1, 0, 1]
    let d := G.val.mulVec ![esDir pq.1 pq.2 0, esDir pq.1 pq.2 1, 1, 0]
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      a * c 0 + b * c 2 = 0 ∧ a * c 1 + b * c 3 = 0 ∧
      a * d 0 + b * d 2 = 0 ∧ a * d 1 + b * d 3 = 0
  have hsub : ((X ×ˢ X).filter fun pq =>
      (esLine pq.1 pq.2 : Set (Fin 3 → ℝ)) ⊆ {p : Fin 3 → ℝ |
        let v := M.val.mulVec ![p 0, p 1, p 2, 1]; v 0 * v 3 = v 1 * v 2}) ⊆ R1 M ∪ R1 M₂ := by
    intro pq hpq
    obtain ⟨hprod, hline⟩ := Finset.mem_filter.mp hpq
    set b₄ : Fin 4 → ℝ := ![esBase pq.1 pq.2 0, esBase pq.1 pq.2 1, 0, 1]
    set d₄ : Fin 4 → ℝ := ![esDir pq.1 pq.2 0, esDir pq.1 pq.2 1, 1, 0]
    set c := M.val.mulVec b₄
    set d := M.val.mulVec d₄
    have hpt : ∀ u : ℝ, (c 0 + u * d 0) * (c 3 + u * d 3) = (c 1 + u * d 1) * (c 2 + u * d 2) := by
      intro u
      have hu := hline (esBase_add_smul_mem_esLine pq.1 pq.2 u)
      have hvec : ![(esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 0,
                    (esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 1,
                    (esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 2, 1] = b₄ + u • d₄ := by
        ext i; fin_cases i <;> simp [b₄, d₄, esBase, esDir]
      have hmul : M.val.mulVec (b₄ + u • d₄) = c + u • d := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      change (M.val.mulVec ![(esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 0,
          (esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 1,
          (esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 2, 1]) 0 *
        (M.val.mulVec ![(esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 0,
          (esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 1,
          (esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 2, 1]) 3 =
        (M.val.mulVec ![(esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 0,
          (esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 1,
          (esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 2, 1]) 1 *
        (M.val.mulVec ![(esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 0,
          (esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 1,
          (esBase pq.1 pq.2 + u • esDir pq.1 pq.2) 2, 1]) 2 at hu
      rw [hvec, hmul] at hu
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hu
    have h0 := hpt 0; simp at h0
    have h1 := hpt 1; have hm1 := hpt (-1)
    have hd : d 0 * d 3 = d 1 * d 2 := by linarith
    have hcd : c 0 * d 3 + d 0 * c 3 = c 1 * d 2 + d 1 * c 2 := by linarith
    have hNM : (M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℝ).val * M.val = 1 := M.inv_mul
    have hc0 : c ≠ 0 := by
      intro hc
      have h1 : (M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℝ).val.mulVec c = 0 := by rw [hc, Matrix.mulVec_zero]
      simp only [c, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec] at h1
      have := congrFun h1 3; simp [b₄] at this
    have hd0 : d ≠ 0 := by
      intro hd'
      have h1 : (M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℝ).val.mulVec d = 0 := by rw [hd', Matrix.mulVec_zero]
      simp only [d, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec] at h1
      have := congrFun h1 2; simp [d₄] at this
    rcases quadric_pencil_ruling hc0 hd0 h0 hd hcd with hr1 | hr2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hprod, hr1⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hprod, ?_⟩
      obtain ⟨a, b, hab, e1, e2, e3, e4⟩ := hr2
      have hcb := hM₂_vec b₄
      have hdb := hM₂_vec d₄
      exact ⟨a, b, hab, by rw [hcb.1, hcb.2.2.1]; exact e1, by rw [hcb.2.1, hcb.2.2.2]; exact e2,
        by rw [hdb.1, hdb.2.2.1]; exact e3, by rw [hdb.2.1, hdb.2.2.2]; exact e4⟩
  calc ((X ×ˢ X).filter _).card
      ≤ (R1 M ∪ R1 M₂).card := Finset.card_le_card hsub
    _ ≤ (R1 M).card + (R1 M₂).card := Finset.card_union_le _ _
    _ ≤ 2 * max (maxOnConic X) 2 + 2 * max (maxOnConic X) 2 :=
        add_le_add (card_ruling1_le X M) (card_ruling1_le X M₂)
    _ = 4 * max (maxOnConic X) 2 := by ring

end Erdos655
