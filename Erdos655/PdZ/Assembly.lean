module

public import Erdos655.Setup
public import Erdos655.PdZ.Grid

@[expose] public section

/-!
# PdZ2 (abstract part): B16 and the B17 skeleton

Lemmas B16, B17. `hypPdZ2w_of_geo` takes the geometric objects
(`Conic`, `par`, `slope`, `Dom`, `Inc`, `Xbad`) as parameters and the geometric lemmas B4
(`par_slope`, `vertical_le_one`), B8 (`curve_chains`), B12 (`triple_mult_le_eight`) and B13
(`card_Xbad_le`, `card_through_le`) as hypotheses, in the exact form of the geometry
files, and proves the `HypPdZ2w` statement (exponent `6/5`).
-/

open Finset EuclideanGeometry

namespace Erdos655.PdZ2

set_option maxHeartbeats 800000 in
/-- B16: the distance energy of `φ(A)` is at most the grid incidence count. -/
lemma distEnergy_le_inc (φ : ℝ → ℝ²) (A : Finset ℝ) (Inc : ℝ × ℝ → ℝ × ℝ → Prop)
    [∀ a b, Decidable (Inc a b)]
    (hInc : ∀ x γ, Inc x γ ↔ dist (φ x.1) (φ γ.1) = dist (φ x.2) (φ γ.2)) :
    distEnergy (A.image φ) ≤ (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => Inc q.1 q.2).card := by
  classical
  unfold distEnergy
  refine Finset.card_le_card_of_surjOn
    (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((φ q.1.1, φ q.2.1), (φ q.1.2, φ q.2.2))) ?_
  intro pq hpq
  rw [Finset.mem_coe] at hpq
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_image] at hpq
  obtain ⟨⟨⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩, _⟩, ⟨⟨c, hc, hqc⟩, ⟨d, hd, hqd⟩, _⟩⟩, hdist⟩ := hpq
  refine ⟨((a, c), (b, d)), ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hc⟩,
      Finset.mem_product.mpr ⟨hb, hd⟩⟩, (hInc _ _).mpr ?_⟩
    show dist (φ a) (φ b) = dist (φ c) (φ d)
    rw [hpa, hpb, hqc, hqd]
    exact hdist
  · obtain ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ := pq
    simp only at hpa hpb hqc hqd
    simp only [hpa, hpb, hqc, hqd]

/-- B17 core: `D(S) ≥ |S|^{6/5} / (9.6·10⁷)` from a parameter set `A ⊆ ℝ`, a map `φ` injective on
`A` with `φ(A) ⊆ S` missing at most 2 points, and the counting facts B8, B12, B13. -/
theorem distinct_ge_of_grid {S : Finset ℝ²} (hS : 2 ≤ S.card) (A : Finset ℝ) (φ : ℝ → ℝ²)
    (Inc : ℝ × ℝ → ℝ × ℝ → Prop) [∀ a b, Decidable (Inc a b)]
    (hInc : ∀ x γ, Inc x γ ↔ dist (φ x.1) (φ γ.1) = dist (φ x.2) (φ γ.2))
    (X : Finset (ℝ × ℝ)) (image_sub : A.image φ ⊆ S) (injOn : Set.InjOn φ A)
    (card_le : S.card ≤ A.card + 2) (hX : X.card ≤ 8 * A.card)
    (hthrough : ∀ x ∈ A ×ˢ A, ((A ×ˢ A).filter (Inc x)).card ≤ 4 * A.card)
    (htriple : ∀ x y z : ℝ × ℝ, x ∈ A ×ˢ A \ X → y ∈ A ×ˢ A \ X → z ∈ A ×ˢ A \ X →
      x ≠ y → x ≠ z → y ≠ z →
        ((A ×ˢ A).filter fun γ => Inc x γ ∧ Inc y γ ∧ Inc z γ).card ≤ 8)
    (hchain : ∀ γ ∈ A ×ˢ A, ∃ (κ : ℝ × ℝ → Fin 16 × Fin 16) (s : Fin 16 × Fin 16 → Bool),
      ∀ x y : ℝ × ℝ, x ∈ A ×ˢ A → y ∈ A ×ˢ A → Inc x γ → Inc y γ → κ x = κ y →
        (x.1 = y.1 → x = y) ∧ (x.1 < y.1 → if s (κ x) then x.2 < y.2 else y.2 < x.2)) :
    (1 / 96000000 : ℝ) * (S.card : ℝ) ^ ((6 : ℝ) / 5) ≤ (distinctDistances S : ℝ) := by
  classical
  have hD1 : (1 : ℝ) ≤ distinctDistances S := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hmem : dist p q ∈ distanceSet S :=
      Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩
    have hpos : 0 < distinctDistances S := Finset.card_pos.mpr ⟨_, hmem⟩
    exact_mod_cast hpos
  rcases Nat.lt_or_ge A.card 2 with hsmall | hbig
  · have hS3 : (S.card : ℝ) ≤ 3 := by
      have := card_le
      exact_mod_cast (by omega : S.card ≤ 3)
    have h9 : (S.card : ℝ) ^ ((6 : ℝ) / 5) ≤ 9 := by
      calc (S.card : ℝ) ^ ((6 : ℝ) / 5) ≤ (3 : ℝ) ^ ((6 : ℝ) / 5) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hS3 (by norm_num)
        _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 9 := by rw [Real.rpow_two]; norm_num
    linarith
  · have hTcard : (A.image φ).card = A.card := Finset.card_image_of_injOn injOn
    have hElow := lem_Elow (A.image φ)
    rw [hTcard] at hElow
    have hB16 : (distEnergy (A.image φ) : ℝ) ≤
        ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => Inc q.1 q.2).card : ℝ) := by
      exact_mod_cast distEnergy_le_inc φ A Inc hInc
    have hB15 := incidence_bound_abs A Inc X hbig hX hthrough htriple hchain
    have hsubD : distanceSet (A.image φ) ⊆ distanceSet S := by
      intro d hd
      unfold distanceSet at hd ⊢
      rw [Finset.mem_image] at hd ⊢
      obtain ⟨pq, hpq, rfl⟩ := hd
      rw [Finset.mem_offDiag] at hpq
      exact ⟨pq, Finset.mem_offDiag.mpr ⟨image_sub hpq.1, image_sub hpq.2.1, hpq.2.2⟩, rfl⟩
    have hDmono : (distinctDistances (A.image φ) : ℝ) ≤ distinctDistances S := by
      exact_mod_cast Finset.card_le_card hsubD
    have hm2 : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hbig
    have hmpos : (0 : ℝ) < A.card := by linarith
    have hSm : (S.card : ℝ) ≤ (A.card : ℝ) + 2 := by exact_mod_cast card_le
    have hDT0 : (0 : ℝ) ≤ distinctDistances (A.image φ) := Nat.cast_nonneg _
    set mR : ℝ := (A.card : ℝ) with hmR
    set DS : ℝ := (distinctDistances S : ℝ) with hDS
    set DT : ℝ := (distinctDistances (A.image φ) : ℝ) with hDT
    set E : ℝ := (distEnergy (A.image φ) : ℝ) with hE
    set Ir : ℝ := ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => Inc q.1 q.2).card : ℝ)
      with hIr
    have hpow0 : 0 < mR ^ ((14 : ℝ) / 5) := Real.rpow_pos_of_pos hmpos _
    have hsplit : mR ^ 4 = mR ^ ((14 : ℝ) / 5) * mR ^ ((6 : ℝ) / 5) := by
      rw [← Real.rpow_add hmpos, ← Real.rpow_natCast]
      norm_num
    have h1 : mR ^ 4 ≤ 4 * (mR ^ 2 * (mR - 1) ^ 2) := by
      have ha : (0 : ℝ) ≤ 3 * mR - 2 := by linarith
      have hb : (0 : ℝ) ≤ mR - 2 := by linarith
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg mR) ha) hb]
    have h2 : DT * E ≤ DS * (6000000 * mR ^ ((14 : ℝ) / 5)) := by
      calc DT * E ≤ DT * Ir := mul_le_mul_of_nonneg_left hB16 hDT0
        _ ≤ DT * (6000000 * mR ^ ((14 : ℝ) / 5)) := mul_le_mul_of_nonneg_left hB15 hDT0
        _ ≤ DS * (6000000 * mR ^ ((14 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_right hDmono (by positivity)
    have h3 : mR ^ ((14 : ℝ) / 5) * mR ^ ((6 : ℝ) / 5) ≤ mR ^ ((14 : ℝ) / 5) * (24000000 * DS) := by
      rw [← hsplit]
      nlinarith
    have h4 : mR ^ ((6 : ℝ) / 5) ≤ 24000000 * DS := le_of_mul_le_mul_left h3 hpow0
    have hS2m : (S.card : ℝ) ≤ 2 * mR := by linarith
    have h5 : (S.card : ℝ) ^ ((6 : ℝ) / 5) ≤ 4 * mR ^ ((6 : ℝ) / 5) := by
      calc (S.card : ℝ) ^ ((6 : ℝ) / 5) ≤ (2 * mR) ^ ((6 : ℝ) / 5) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hS2m (by norm_num)
        _ = (2 : ℝ) ^ ((6 : ℝ) / 5) * mR ^ ((6 : ℝ) / 5) := Real.mul_rpow (by norm_num) hmpos.le
        _ ≤ 4 * mR ^ ((6 : ℝ) / 5) := by
            have h24 : (2 : ℝ) ^ ((6 : ℝ) / 5) ≤ 4 := by
              calc (2 : ℝ) ^ ((6 : ℝ) / 5) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := by rw [Real.rpow_two]; norm_num
            exact mul_le_mul_of_nonneg_right h24 (Real.rpow_nonneg hmpos.le _)
    linarith

/-- B17 skeleton in the exact form of the geometry files: instantiate with
`Conic`, `par`, `slope`, `Dom`, `Inc`, `Xbad`, `fun _ _ _ _ => Iff.rfl` and the lemmas `par_slope`,
`vertical_le_one`, `curve_chains`, `triple_mult_le_eight`, `card_Xbad_le`, `card_through_le`.
Conclusion: the `HypPdZ2w` statement with `c₂ = 1 / (9.6·10⁷)`. -/
theorem hypPdZ2w_of_geo
    (Cn : MvPolynomial (Fin 2) ℝ → Prop)
    (hCn : ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → f.totalDegree ≤ 2 →
      ¬ containsLine (polyZeroSet f) → ¬ containsCircle (polyZeroSet f) → Cn f)
    (par : MvPolynomial (Fin 2) ℝ → ℝ² → ℝ → ℝ²) (slope : ℝ² → ℝ² → ℝ)
    (Dom : MvPolynomial (Fin 2) ℝ → ℝ² → Set ℝ)
    (Inc : MvPolynomial (Fin 2) ℝ → ℝ² → ℝ × ℝ → ℝ × ℝ → Prop)
    [∀ f z₀ x γ, Decidable (Inc f z₀ x γ)]
    (Xbad : MvPolynomial (Fin 2) ℝ → ℝ² → Finset ℝ → Finset (ℝ × ℝ))
    (hInc : ∀ f z₀ x γ, Inc f z₀ x γ ↔
      dist (par f z₀ x.1) (par f z₀ γ.1) = dist (par f z₀ x.2) (par f z₀ γ.2))
    (par_slope : ∀ {f : MvPolynomial (Fin 2) ℝ}, Cn f → ∀ {z₀ z : ℝ²},
      z₀ ∈ polyZeroSet f → z ∈ polyZeroSet f → z 0 ≠ z₀ 0 →
        slope z₀ z ∈ Dom f z₀ ∧ par f z₀ (slope z₀ z) = z)
    (vertical_le_one : ∀ {f : MvPolynomial (Fin 2) ℝ}, Cn f → ∀ {z₀ : ℝ²},
      z₀ ∈ polyZeroSet f → ∀ {T : Finset ℝ²},
        (∀ z ∈ T, z ∈ polyZeroSet f ∧ z ≠ z₀ ∧ z 0 = z₀ 0) → T.card ≤ 1)
    (curve_chains : ∀ {f : MvPolynomial (Fin 2) ℝ}, Cn f → ∀ {z₀ : ℝ²},
      z₀ ∈ polyZeroSet f → ∀ b d : ℝ,
        ∃ (κ : ℝ × ℝ → Fin 16 × Fin 16) (s : Fin 16 × Fin 16 → Bool), ∀ x y : ℝ × ℝ,
          x.1 ∈ Dom f z₀ → x.2 ∈ Dom f z₀ → y.1 ∈ Dom f z₀ → y.2 ∈ Dom f z₀ →
          Inc f z₀ x (b, d) → Inc f z₀ y (b, d) → κ x = κ y →
            (x.1 = y.1 → x = y) ∧ (x.1 < y.1 → if s (κ x) then x.2 < y.2 else y.2 < x.2))
    (triple_mult_le_eight : ∀ {f : MvPolynomial (Fin 2) ℝ}, Cn f → ∀ {z₀ : ℝ²},
      z₀ ∈ polyZeroSet f → ∀ {A : Finset ℝ}, (A : Set ℝ) ⊆ Dom f z₀ →
        ∀ {x y z : ℝ × ℝ}, x ∈ A ×ˢ A \ Xbad f z₀ A → y ∈ A ×ˢ A \ Xbad f z₀ A →
          z ∈ A ×ˢ A \ Xbad f z₀ A → x ≠ y → x ≠ z → y ≠ z →
            ((A ×ˢ A).filter fun γ => Inc f z₀ x γ ∧ Inc f z₀ y γ ∧ Inc f z₀ z γ).card ≤ 8)
    (card_Xbad_le : ∀ {f : MvPolynomial (Fin 2) ℝ}, Cn f → ∀ {z₀ : ℝ²},
      z₀ ∈ polyZeroSet f → ∀ {A : Finset ℝ}, (A : Set ℝ) ⊆ Dom f z₀ →
        (Xbad f z₀ A).card ≤ 8 * A.card)
    (card_through_le : ∀ {f : MvPolynomial (Fin 2) ℝ}, Cn f → ∀ {z₀ : ℝ²},
      z₀ ∈ polyZeroSet f → ∀ {A : Finset ℝ}, (A : Set ℝ) ⊆ Dom f z₀ → ∀ x : ℝ × ℝ,
        ((A ×ˢ A).filter (Inc f z₀ x)).card ≤ 4 * A.card) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (f : MvPolynomial (Fin 2) ℝ), f ≠ 0 → f.totalDegree ≤ 2 →
        ¬ containsLine (polyZeroSet f) → ¬ containsCircle (polyZeroSet f) →
        ∀ (S : Finset ℝ²), 2 ≤ S.card → (S : Set ℝ²) ⊆ polyZeroSet f →
          c₂ * (S.card : ℝ) ^ ((6 : ℝ) / 5) ≤ (distinctDistances S : ℝ) := by
  refine ⟨1 / 96000000, by norm_num, ?_⟩
  intro f hf0 hdeg hl hc S hS hSZ
  have hf : Cn f := hCn f hf0 hdeg hl hc
  obtain ⟨z₀, hz₀S⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hz₀ : z₀ ∈ polyZeroSet f := hSZ hz₀S
  set S' := S.filter (fun z => z 0 ≠ z₀ 0) with hS'
  set F := S.filter (fun z => z ≠ z₀ ∧ z 0 = z₀ 0) with hF
  have hS'Z : ∀ z ∈ S', z ∈ polyZeroSet f ∧ z 0 ≠ z₀ 0 := by
    intro z hz
    rw [hS', Finset.mem_filter] at hz
    exact ⟨hSZ hz.1, hz.2⟩
  have hpar : ∀ z ∈ S', par f z₀ (slope z₀ z) = z := fun z hz =>
    (par_slope hf hz₀ (hS'Z z hz).1 (hS'Z z hz).2).2
  set A := S'.image (slope z₀) with hAdef
  have hAD : (A : Set ℝ) ⊆ Dom f z₀ := by
    intro t ht
    rw [Finset.mem_coe, hAdef, Finset.mem_image] at ht
    obtain ⟨z, hz, rfl⟩ := ht
    exact (par_slope hf hz₀ (hS'Z z hz).1 (hS'Z z hz).2).1
  have himg : A.image (par f z₀) ⊆ S := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    rw [hAdef, Finset.mem_image] at ht
    obtain ⟨z, hz, rfl⟩ := ht
    rw [hpar z hz]
    rw [hS', Finset.mem_filter] at hz
    exact hz.1
  have hinj : Set.InjOn (par f z₀) A := by
    intro t ht t' ht' heq
    rw [Finset.mem_coe, hAdef, Finset.mem_image] at ht ht'
    obtain ⟨z, hz, rfl⟩ := ht
    obtain ⟨z', hz', rfl⟩ := ht'
    rw [hpar z hz, hpar z' hz'] at heq
    rw [heq]
  have hAcard : A.card = S'.card := by
    rw [hAdef]
    apply Finset.card_image_of_injOn
    intro z hz z' hz' heq
    have h := congrArg (par f z₀) heq
    rwa [hpar z hz, hpar z' hz'] at h
  have hvert : F.card ≤ 1 := by
    apply vertical_le_one hf hz₀
    intro z hz
    rw [hF, Finset.mem_filter] at hz
    exact ⟨hSZ hz.1, hz.2.1, hz.2.2⟩
  have hcard : S.card ≤ A.card + 2 := by
    have hsub : S ⊆ (S' ∪ F) ∪ {z₀} := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_singleton, hS', hF, Finset.mem_filter]
      by_cases h0 : z 0 = z₀ 0 <;> by_cases hzz : z = z₀ <;> tauto
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S' ∪ F) {z₀}
    have h3 := Finset.card_union_le S' F
    rw [Finset.card_singleton] at h2
    omega
  refine distinct_ge_of_grid hS A (par f z₀) (Inc f z₀) (hInc f z₀) (Xbad f z₀ A) himg hinj hcard
    (card_Xbad_le hf hz₀ hAD) (fun x _ => card_through_le hf hz₀ hAD x)
    (fun x y z hx hy hz hxy hxz hyz => triple_mult_le_eight hf hz₀ hAD hx hy hz hxy hxz hyz) ?_
  rintro ⟨b, d⟩ _
  obtain ⟨κ, s, h⟩ := curve_chains hf hz₀ b d
  refine ⟨κ, s, fun x y hx hy hxγ hyγ hκ => h x y ?_ ?_ ?_ ?_ hxγ hyγ hκ⟩
  · exact hAD (Finset.mem_product.mp hx).1
  · exact hAD (Finset.mem_product.mp hx).2
  · exact hAD (Finset.mem_product.mp hy).1
  · exact hAD (Finset.mem_product.mp hy).2

end Erdos655.PdZ2
