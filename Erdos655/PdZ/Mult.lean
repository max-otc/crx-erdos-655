module

public import Erdos655.PdZ.Symm
public import Erdos655.PdZ.Isom

@[expose] public section

open Finset EuclideanGeometry

namespace Erdos655.PdZ2

/-!
# PdZ2: three-point multiplicity (B12) and counts (B13)
-/

/-- Grid points `(a, c)` with `φ(a)` in the `Sym`-orbit of `φ(c)`. -/
noncomputable def Xbad (f : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ²) (A : Finset ℝ) :
    Finset (ℝ × ℝ) := by
  classical
  exact (A ×ˢ A).filter fun x => ∃ σ, IsSym f σ ∧ σ (par f z₀ x.2) = par f z₀ x.1

lemma mem_Xbad {f : MvPolynomial (Fin 2) ℝ} {z₀ : ℝ²} {A : Finset ℝ} {x : ℝ × ℝ} :
    x ∈ Xbad f z₀ A ↔
      x ∈ A ×ˢ A ∧ ∃ σ, IsSym f σ ∧ σ (par f z₀ x.2) = par f z₀ x.1 := by
  classical
  unfold Xbad
  exact Finset.mem_filter

/-! ## Counting helpers -/

lemma card_sph_le_four {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) {A : Finset ℝ} (hA : (A : Set ℝ) ⊆ Dom f z₀) (P : ℝ²) (ρ : ℝ)
    {B : Finset ℝ} (hB : B ⊆ A) (h : ∀ b ∈ B, dist P (par f z₀ b) = ρ) : B.card ≤ 4 := by
  have hBD : (B : Set ℝ) ⊆ Dom f z₀ := fun b hb => hA (hB hb)
  rw [← card_image_par f z₀ hBD]
  apply hf.sphere_card_le_four P ρ
  intro q hq
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
  exact ⟨par_mem hf hz₀ (hBD hb), by rw [Metric.mem_sphere, dist_comm]; exact h b hb⟩

lemma det3_eq_zero_of_bisector {C C' W1 W2 W3 : ℝ²} (hC : C ≠ C')
    (h1 : dist C W1 = dist C' W1) (h2 : dist C W2 = dist C' W2) (h3 : dist C W3 = dist C' W3) :
    det3 W1 W2 W3 = 0 := by
  rw [dist_eq_dist_iff] at h1 h2 h3
  have hn : C' 0 - C 0 ≠ 0 ∨ C' 1 - C 1 ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hC (pt_ext (by linarith [hc.1]) (by linarith [hc.2]))
  have e0 : (C' 0 - C 0) * det3 W1 W2 W3 = 0 := by
    unfold det3
    linear_combination ((W3 1 - W1 1) * (h2 - h1) - (W2 1 - W1 1) * (h3 - h1)) / 2
  have e1 : (C' 1 - C 1) * det3 W1 W2 W3 = 0 := by
    unfold det3
    linear_combination ((W2 0 - W1 0) * (h3 - h1) - (W3 0 - W1 0) * (h2 - h1)) / 2
  rcases hn with h | h
  · exact (mul_eq_zero.mp e0).resolve_left h
  · exact (mul_eq_zero.mp e1).resolve_left h

lemma card_bis_le_two {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) {A : Finset ℝ} (hA : (A : Set ℝ) ⊆ Dom f z₀) {C C' : ℝ²}
    (hC : C ≠ C') {D : Finset ℝ} (hD : D ⊆ A)
    (h : ∀ d ∈ D, dist C (par f z₀ d) = dist C' (par f z₀ d)) : D.card ≤ 2 := by
  by_contra hcon
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < D.card)
  have hDd : ∀ d ∈ D, d ∈ Dom f z₀ := fun d hd => hA (hD hd)
  have inj : ∀ {u v : ℝ}, u ∈ D → v ∈ D → u ≠ v → par f z₀ u ≠ par f z₀ v :=
    fun hu hv huv e => huv (par_injOn f z₀ (hDd _ hu) (hDd _ hv) e)
  exact hf.det3_ne_zero (par_mem hf hz₀ (hDd a ha)) (par_mem hf hz₀ (hDd b hb))
    (par_mem hf hz₀ (hDd c hc)) (inj ha hb hab) (inj ha hc hac) (inj hb hc hbc)
    (det3_eq_zero_of_bisector hC (h a ha) (h b hb) (h c hc))

lemma card_le_of_fibers {S : Finset (ℝ × ℝ)} (p q : ℝ × ℝ → ℝ)
    (hinj : ∀ γ ∈ S, ∀ γ' ∈ S, p γ = p γ' → q γ = q γ' → γ = γ') {m n : ℕ}
    (h1 : (S.image p).card ≤ m) (h2 : ∀ t, ((S.filter fun γ => p γ = t).image q).card ≤ n) :
    S.card ≤ n * m := by
  refine le_trans (Finset.card_le_mul_card_image (f := p) S n fun t _ => ?_)
    (Nat.mul_le_mul_left n h1)
  rw [← Finset.card_image_of_injOn (f := q) (fun γ hγ γ' hγ' e => ?_)]
  · exact h2 t
  · have hγ := Finset.mem_filter.mp hγ
    have hγ' := Finset.mem_filter.mp hγ'
    exact hinj γ hγ.1 γ' hγ'.1 (hγ.2.trans hγ'.2.symm) e

lemma card_pair_fst_le {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) {A : Finset ℝ} (hA : (A : Set ℝ) ⊆ Dom f z₀) {x y : ℝ × ℝ}
    (hx : x ∈ A ×ˢ A) (hy : y ∈ A ×ˢ A) (h1 : x.1 = y.1) (h2 : x.2 ≠ y.2) :
    ((A ×ˢ A).filter fun γ => Inc f z₀ x γ ∧ Inc f z₀ y γ).card ≤ 8 := by
  have hx2 : x.2 ∈ A := (Finset.mem_product.mp hx).2
  have hy2 : y.2 ∈ A := (Finset.mem_product.mp hy).2
  have hC : par f z₀ x.2 ≠ par f z₀ y.2 := fun e => h2 (par_injOn f z₀ (hA hx2) (hA hy2) e)
  refine card_le_of_fibers (m := 2) (n := 4) Prod.snd Prod.fst
    (fun γ _ γ' _ e2 e1 => Prod.ext e1 e2) ?_ ?_
  · apply card_bis_le_two hf hz₀ hA hC
    · intro d hd
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hγ).1).2
    · intro d hd
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨-, hix, hiy⟩ := Finset.mem_filter.mp hγ
      have e : dist (par f z₀ x.1) (par f z₀ γ.1) = dist (par f z₀ y.1) (par f z₀ γ.1) := by
        rw [h1]
      unfold Inc at hix hiy
      rw [← hix, e, hiy]
  · intro d
    apply card_sph_le_four hf hz₀ hA (par f z₀ x.1) (dist (par f z₀ x.2) (par f z₀ d))
    · intro b hb
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1
    · intro b hb
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hγS, hγd⟩ := Finset.mem_filter.mp hγ
      obtain ⟨-, hix, -⟩ := Finset.mem_filter.mp hγS
      unfold Inc at hix
      rw [hix, hγd]

lemma card_pair_snd_le {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) {A : Finset ℝ} (hA : (A : Set ℝ) ⊆ Dom f z₀) {x y : ℝ × ℝ}
    (hx : x ∈ A ×ˢ A) (hy : y ∈ A ×ˢ A) (h2 : x.2 = y.2) (h1 : x.1 ≠ y.1) :
    ((A ×ˢ A).filter fun γ => Inc f z₀ x γ ∧ Inc f z₀ y γ).card ≤ 8 := by
  have hx1 : x.1 ∈ A := (Finset.mem_product.mp hx).1
  have hy1 : y.1 ∈ A := (Finset.mem_product.mp hy).1
  have hC : par f z₀ x.1 ≠ par f z₀ y.1 := fun e => h1 (par_injOn f z₀ (hA hx1) (hA hy1) e)
  refine card_le_of_fibers (m := 2) (n := 4) Prod.fst Prod.snd
    (fun γ _ γ' _ e1 e2 => Prod.ext e1 e2) ?_ ?_
  · apply card_bis_le_two hf hz₀ hA hC
    · intro b hb
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hγ).1).1
    · intro b hb
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨-, hix, hiy⟩ := Finset.mem_filter.mp hγ
      unfold Inc at hix hiy
      rw [hix, hiy, h2]
  · intro b
    apply card_sph_le_four hf hz₀ hA (par f z₀ x.2) (dist (par f z₀ x.1) (par f z₀ b))
    · intro d hd
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).2
    · intro d hd
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hγS, hγb⟩ := Finset.mem_filter.mp hγ
      obtain ⟨-, hix, -⟩ := Finset.mem_filter.mp hγS
      unfold Inc at hix
      rw [← hix, hγb]

/-! ## The Cramer map -/

/-- Solution `B` of `u · B = e · D + k₁`, `w · B = g · D + k₂`, as an affine map of `D`. -/
noncomputable def cramerAff (u0 u1 w0 w1 e0 e1 g0 g1 k1 k2 : ℝ) : ℝ² →ᵃ[ℝ] ℝ² :=
  mkAff ((e0 * w1 - g0 * u1) / (u0 * w1 - u1 * w0)) ((e1 * w1 - g1 * u1) / (u0 * w1 - u1 * w0))
    ((k1 * w1 - k2 * u1) / (u0 * w1 - u1 * w0))
    ((u0 * g0 - w0 * e0) / (u0 * w1 - u1 * w0)) ((u0 * g1 - w0 * e1) / (u0 * w1 - u1 * w0))
    ((u0 * k2 - w0 * k1) / (u0 * w1 - u1 * w0))

lemma cramerAff_spec {u0 u1 w0 w1 e0 e1 g0 g1 k1 k2 : ℝ} (hΔ : u0 * w1 - u1 * w0 ≠ 0)
    {B D : ℝ²} (h1 : u0 * B 0 + u1 * B 1 = e0 * D 0 + e1 * D 1 + k1)
    (h2 : w0 * B 0 + w1 * B 1 = g0 * D 0 + g1 * D 1 + k2) :
    B = cramerAff u0 u1 w0 w1 e0 e1 g0 g1 k1 k2 D := by
  apply pt_ext
  · rw [cramerAff, mkAff_apply0]
    have e : (e0 * w1 - g0 * u1) / (u0 * w1 - u1 * w0) * D 0
        + (e1 * w1 - g1 * u1) / (u0 * w1 - u1 * w0) * D 1
        + (k1 * w1 - k2 * u1) / (u0 * w1 - u1 * w0)
        = ((e0 * w1 - g0 * u1) * D 0 + (e1 * w1 - g1 * u1) * D 1 + (k1 * w1 - k2 * u1))
          / (u0 * w1 - u1 * w0) := by ring
    rw [e, eq_div_iff hΔ]
    linear_combination w1 * h1 - u1 * h2
  · rw [cramerAff, mkAff_apply1]
    have e : (u0 * g0 - w0 * e0) / (u0 * w1 - u1 * w0) * D 0
        + (u0 * g1 - w0 * e1) / (u0 * w1 - u1 * w0) * D 1
        + (u0 * k2 - w0 * k1) / (u0 * w1 - u1 * w0)
        = ((u0 * g0 - w0 * e0) * D 0 + (u0 * g1 - w0 * e1) * D 1 + (u0 * k2 - w0 * k1))
          / (u0 * w1 - u1 * w0) := by ring
    rw [e, eq_div_iff hΔ]
    linear_combination u0 * h2 - w0 * h1

/-- The affine map sending `D` to the `B` with `|P i - B| = |C i - D|` for `i = 0, 1, 2`. -/
noncomputable def cramer (P C : Fin 3 → ℝ²) : ℝ² →ᵃ[ℝ] ℝ² :=
  cramerAff (P 1 0 - P 0 0) (P 1 1 - P 0 1) (P 2 0 - P 0 0) (P 2 1 - P 0 1)
    (C 1 0 - C 0 0) (C 1 1 - C 0 1) (C 2 0 - C 0 0) (C 2 1 - C 0 1)
    ((P 1 0 ^ 2 + P 1 1 ^ 2 - P 0 0 ^ 2 - P 0 1 ^ 2 - C 1 0 ^ 2 - C 1 1 ^ 2 + C 0 0 ^ 2
      + C 0 1 ^ 2) / 2)
    ((P 2 0 ^ 2 + P 2 1 ^ 2 - P 0 0 ^ 2 - P 0 1 ^ 2 - C 2 0 ^ 2 - C 2 1 ^ 2 + C 0 0 ^ 2
      + C 0 1 ^ 2) / 2)

lemma cramer_of_dist {P C : Fin 3 → ℝ²} (hΔ : det3 (P 0) (P 1) (P 2) ≠ 0) {B D : ℝ²}
    (h : ∀ i, dist (P i) B = dist (C i) D) : B = cramer P C D := by
  have q0 := dist_eq_dist_iff.mp (h 0)
  have q1 := dist_eq_dist_iff.mp (h 1)
  have q2 := dist_eq_dist_iff.mp (h 2)
  exact cramerAff_spec hΔ (by linear_combination (q0 - q1) / 2)
    (by linear_combination (q0 - q2) / 2)

/-! ## B12 -/

lemma card_general_le_four {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) {A : Finset ℝ} (hA : (A : Set ℝ) ⊆ Dom f z₀)
    {X : Fin 3 → ℝ × ℝ} (hXA : ∀ i, X i ∈ A ×ˢ A) (hbad : X 0 ∉ Xbad f z₀ A)
    (h1 : ∀ i j, i ≠ j → (X i).1 ≠ (X j).1) (h2 : ∀ i j, i ≠ j → (X i).2 ≠ (X j).2) :
    ((A ×ˢ A).filter fun γ => ∀ i, Inc f z₀ (X i) γ).card ≤ 4 := by
  classical
  have hA1 : ∀ i, (X i).1 ∈ A := fun i => (Finset.mem_product.mp (hXA i)).1
  have hA2 : ∀ i, (X i).2 ∈ A := fun i => (Finset.mem_product.mp (hXA i)).2
  let P : Fin 3 → ℝ² := fun i => par f z₀ (X i).1
  let C : Fin 3 → ℝ² := fun i => par f z₀ (X i).2
  have hPZ : ∀ i, P i ∈ polyZeroSet f := fun i => par_mem hf hz₀ (hA (hA1 i))
  have hCZ : ∀ i, C i ∈ polyZeroSet f := fun i => par_mem hf hz₀ (hA (hA2 i))
  have hPne : ∀ i j, i ≠ j → P i ≠ P j := fun i j hij e =>
    h1 i j hij (par_injOn f z₀ (hA (hA1 i)) (hA (hA1 j)) e)
  have hCne : ∀ i j, i ≠ j → C i ≠ C j := fun i j hij e =>
    h2 i j hij (par_injOn f z₀ (hA (hA2 i)) (hA (hA2 j)) e)
  have hΔP : det3 (P 0) (P 1) (P 2) ≠ 0 := hf.det3_ne_zero (hPZ 0) (hPZ 1) (hPZ 2)
    (hPne 0 1 (by decide)) (hPne 0 2 (by decide)) (hPne 1 2 (by decide))
  have hΔC : det3 (C 0) (C 1) (C 2) ≠ 0 := hf.det3_ne_zero (hCZ 0) (hCZ 1) (hCZ 2)
    (hCne 0 1 (by decide)) (hCne 0 2 (by decide)) (hCne 1 2 (by decide))
  have hmem : ∀ γ ∈ (A ×ˢ A).filter (fun γ => ∀ i, Inc f z₀ (X i) γ),
      γ.1 ∈ A ∧ γ.2 ∈ A := fun γ hγ => Finset.mem_product.mp (Finset.mem_filter.mp hγ).1
  have hT : ∀ γ ∈ (A ×ˢ A).filter (fun γ => ∀ i, Inc f z₀ (X i) γ),
      par f z₀ γ.1 = cramer P C (par f z₀ γ.2) := by
    intro γ hγ
    have hi := (Finset.mem_filter.mp hγ).2
    exact cramer_of_dist hΔP (fun i => hi i)
  by_contra hcon
  have h5 : 5 ≤ ((A ×ˢ A).filter fun γ => ∀ i, Inc f z₀ (X i) γ).card := by omega
  have hinjD : Set.InjOn (fun γ : ℝ × ℝ => par f z₀ γ.2)
      ((A ×ˢ A).filter fun γ => ∀ i, Inc f z₀ (X i) γ) := by
    intro γ hγ γ' hγ' e
    have e2 : γ.2 = γ'.2 := par_injOn f z₀ (hA (hmem γ hγ).2) (hA (hmem γ' hγ').2) e
    have e1 : γ.1 = γ'.1 := par_injOn f z₀ (hA (hmem γ hγ).1) (hA (hmem γ' hγ').1) (by
      rw [hT γ hγ, hT γ' hγ']
      exact congrArg _ e)
    exact Prod.ext e1 e2
  have hDcard : 5 ≤ (((A ×ˢ A).filter fun γ => ∀ i, Inc f z₀ (X i) γ).image
      (fun γ => par f z₀ γ.2)).card := by
    rw [Finset.card_image_of_injOn hinjD]; exact h5
  have hDZ : ((((A ×ˢ A).filter fun γ => ∀ i, Inc f z₀ (X i) γ).image
      (fun γ => par f z₀ γ.2) : Finset ℝ²) : Set ℝ²) ⊆ polyZeroSet f := by
    intro q hq
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hq
    exact par_mem hf hz₀ (hA (hmem γ hγ).2)
  have hmaps : Set.MapsTo (cramer P C) (polyZeroSet f) (polyZeroSet f) := by
    apply hf.mapsTo_of_five (cramer P C) hDcard hDZ
    intro q hq
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hq
    rw [← hT γ hγ]
    exact par_mem hf hz₀ (hA (hmem γ hγ).1)
  -- `E_i(v) = |T v - P i|² - |v - C i|²` vanishes on `Z`
  have hE : ∀ i, ∀ v ∈ polyZeroSet f, sqd (P i) (cramer P C v) - sqd (C i) v = 0 := by
    intro i
    refine hf.vanish_of_five' ?_ hDcard hDZ ?_
    · exact ((isQ_sqd (P i)).comp (isAff_affineMap _ 0) (isAff_affineMap _ 1)).sub
        (isQ_sqd (C i))
    · intro q hq
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hq
      have hi : dist (P i) (par f z₀ γ.1) = dist (C i) (par f z₀ γ.2) :=
        (Finset.mem_filter.mp hγ).2 i
      beta_reduce
      rw [← hT γ hγ, sqd_eq, sqd_eq, dist_comm (par f z₀ γ.1), dist_comm (par f z₀ γ.2), hi,
        sub_self]
  have hTC : ∀ j, cramer P C (C j) = P j := by
    intro j
    have := hE j (C j) (hCZ j)
    rw [sqd_eq, sqd_eq, dist_self, zero_pow two_ne_zero, sub_zero] at this
    exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this)
  have hdist : ∀ i j, dist (P i) (P j) = dist (C i) (C j) := by
    intro i j
    have := hE i (C j) (hCZ j)
    rw [sqd_eq, sqd_eq, hTC j, sub_eq_zero] at this
    rw [dist_comm (P i), dist_comm (C i)]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp this
  have hnc : ¬ Collinear ℝ (Set.range C) := fun hcol =>
    hΔC (det3_eq_zero_of_collinear hcol (Set.mem_range_self 0) (Set.mem_range_self 1)
      (Set.mem_range_self 2))
  apply hbad
  rw [mem_Xbad]
  refine ⟨hXA 0, ?_⟩
  rcases isometry_of_triangle (cramer P C) hnc hTC hdist with ⟨g, hg⟩ | ⟨g, hg⟩
  · refine ⟨g.apply, ⟨Or.inl ⟨g, rfl⟩, by rw [← hg]; exact hmaps⟩, ?_⟩
    rw [← hg]; exact hTC 0
  · refine ⟨g.apply, ⟨Or.inr ⟨g, rfl⟩, by rw [← hg]; exact hmaps⟩, ?_⟩
    rw [← hg]; exact hTC 0

/-- **B12.** Three distinct good grid points lie on at most 8 common curves. -/
lemma triple_mult_le_eight {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) {A : Finset ℝ} (hA : (A : Set ℝ) ⊆ Dom f z₀)
    {x y z : ℝ × ℝ} (hx : x ∈ A ×ˢ A \ Xbad f z₀ A) (hy : y ∈ A ×ˢ A \ Xbad f z₀ A)
    (hz : z ∈ A ×ˢ A \ Xbad f z₀ A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((A ×ˢ A).filter fun γ => Inc f z₀ x γ ∧ Inc f z₀ y γ ∧ Inc f z₀ z γ).card ≤ 8 := by
  obtain ⟨hxA, hxb⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyA, -⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hzA, -⟩ := Finset.mem_sdiff.mp hz
  have pair : ∀ u w : ℝ × ℝ,
      (∀ γ, (Inc f z₀ x γ ∧ Inc f z₀ y γ ∧ Inc f z₀ z γ) → Inc f z₀ u γ ∧ Inc f z₀ w γ) →
      ((A ×ˢ A).filter fun γ => Inc f z₀ u γ ∧ Inc f z₀ w γ).card ≤ 8 →
      ((A ×ˢ A).filter fun γ => Inc f z₀ x γ ∧ Inc f z₀ y γ ∧ Inc f z₀ z γ).card ≤ 8 :=
    fun u w himp h => le_trans
      (Finset.card_le_card (Finset.monotone_filter_right _ (fun γ _ hγ => himp γ hγ))) h
  by_cases e1 : x.1 = y.1
  · exact pair x y (fun γ h => ⟨h.1, h.2.1⟩)
      (card_pair_fst_le hf hz₀ hA hxA hyA e1 (fun e => hxy (Prod.ext e1 e)))
  by_cases e2 : x.1 = z.1
  · exact pair x z (fun γ h => ⟨h.1, h.2.2⟩)
      (card_pair_fst_le hf hz₀ hA hxA hzA e2 (fun e => hxz (Prod.ext e2 e)))
  by_cases e3 : y.1 = z.1
  · exact pair y z (fun γ h => ⟨h.2.1, h.2.2⟩)
      (card_pair_fst_le hf hz₀ hA hyA hzA e3 (fun e => hyz (Prod.ext e3 e)))
  by_cases e4 : x.2 = y.2
  · exact pair x y (fun γ h => ⟨h.1, h.2.1⟩) (card_pair_snd_le hf hz₀ hA hxA hyA e4 e1)
  by_cases e5 : x.2 = z.2
  · exact pair x z (fun γ h => ⟨h.1, h.2.2⟩) (card_pair_snd_le hf hz₀ hA hxA hzA e5 e2)
  by_cases e6 : y.2 = z.2
  · exact pair y z (fun γ h => ⟨h.2.1, h.2.2⟩) (card_pair_snd_le hf hz₀ hA hyA hzA e6 e3)
  have hX1 : ∀ i j : Fin 3, i ≠ j → (![x, y, z] i).1 ≠ (![x, y, z] j).1 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact e1 | exact e2 | exact e3
      | exact fun h => e1 h.symm | exact fun h => e2 h.symm | exact fun h => e3 h.symm
  have hX2 : ∀ i j : Fin 3, i ≠ j → (![x, y, z] i).2 ≠ (![x, y, z] j).2 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact e4 | exact e5 | exact e6
      | exact fun h => e4 h.symm | exact fun h => e5 h.symm | exact fun h => e6 h.symm
  have hXA : ∀ i, ![x, y, z] i ∈ A ×ˢ A := by
    intro i; fin_cases i
    exacts [hxA, hyA, hzA]
  have key := card_general_le_four hf hz₀ hA hXA hxb hX1 hX2
  have hfilt : ((A ×ˢ A).filter fun γ => Inc f z₀ x γ ∧ Inc f z₀ y γ ∧ Inc f z₀ z γ)
      = ((A ×ˢ A).filter fun γ => ∀ i : Fin 3, Inc f z₀ (![x, y, z] i) γ) := by
    apply Finset.filter_congr
    intro γ _
    constructor
    · rintro ⟨h1, h2, h3⟩ i
      fin_cases i
      exacts [h1, h2, h3]
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  rw [hfilt]
  exact le_trans key (by norm_num)

/-! ## B13 -/

/-- **B13.** -/
lemma card_Xbad_le {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) {A : Finset ℝ} (hA : (A : Set ℝ) ⊆ Dom f z₀) :
    (Xbad f z₀ A).card ≤ 8 * A.card := by
  refine le_trans (Finset.card_le_mul_card_image (f := Prod.snd) _ 8 fun c hc => ?_)
    (Nat.mul_le_mul_left 8 ?_)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hcA : x.2 ∈ A := (Finset.mem_product.mp (mem_Xbad.mp hx).1).2
    have hinj : Set.InjOn (fun y : ℝ × ℝ => par f z₀ y.1)
        ((Xbad f z₀ A).filter fun y => y.2 = x.2) := by
      intro y hy y' hy' e
      have hy := Finset.mem_filter.mp hy
      have hy' := Finset.mem_filter.mp hy'
      have h1 := (Finset.mem_product.mp (mem_Xbad.mp hy.1).1).1
      have h1' := (Finset.mem_product.mp (mem_Xbad.mp hy'.1).1).1
      exact Prod.ext (par_injOn f z₀ (hA h1) (hA h1') e) (hy.2.trans hy'.2.symm)
    rw [← Finset.card_image_of_injOn hinj]
    apply hf.orbit_card_le_eight
      ⟨z₀, hz₀, par f z₀ x.2, par_mem hf hz₀ (hA hcA), (par_ne (hA hcA)).symm⟩
      (par_mem hf hz₀ (hA hcA))
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hyX, hy2⟩ := Finset.mem_filter.mp hy
    obtain ⟨-, σ, hσ, hσy⟩ := mem_Xbad.mp hyX
    exact ⟨σ, hσ, by rw [← hy2]; exact hσy⟩
  · apply Finset.card_le_card
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_product.mp (mem_Xbad.mp hx).1).2

/-- **B13.** -/
lemma card_through_le {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) {A : Finset ℝ} (hA : (A : Set ℝ) ⊆ Dom f z₀) (x : ℝ × ℝ) :
    ((A ×ˢ A).filter (Inc f z₀ x)).card ≤ 4 * A.card := by
  refine le_trans (Finset.card_le_mul_card_image (f := Prod.snd) _ 4 fun d _ => ?_)
    (Nat.mul_le_mul_left 4 ?_)
  · rw [← Finset.card_image_of_injOn (f := Prod.fst) (fun γ hγ γ' hγ' e => ?_)]
    · apply card_sph_le_four hf hz₀ hA (par f z₀ x.1) (dist (par f z₀ x.2) (par f z₀ d))
      · intro b hb
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1
      · intro b hb
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hγS, hγd⟩ := Finset.mem_filter.mp hγ
        have hi : Inc f z₀ x γ := (Finset.mem_filter.mp hγS).2
        unfold Inc at hi
        rw [hi, hγd]
    · exact Prod.ext e ((Finset.mem_filter.mp hγ).2.trans (Finset.mem_filter.mp hγ').2.symm)
  · apply Finset.card_le_card
    intro d hd
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hd
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hγ).1).2

end Erdos655.PdZ2
