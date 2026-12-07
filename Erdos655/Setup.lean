module

public import Erdos655.Hypotheses

@[expose] public section

open Filter Finset EuclideanGeometry

namespace Erdos655

/-! ### Section 3: Equal disk counts (Lemma 3.1) -/

lemma sum_sphereCount_eq (X : Finset ℝ²) {x : ℝ²} (hx : x ∈ X) :
    ∑ r ∈ distanceSet X, sphereCount X x r = X.card - 1 := by
  classical
  have hdisj : ∑ r ∈ distanceSet X, sphereCount X x r =
      ((distanceSet X).biUnion (fun r => X.filter fun y => dist x y = r)).card := by
    unfold sphereCount
    rw [Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
  rw [hdisj]
  have hEq : (distanceSet X).biUnion (fun r => X.filter fun y => dist x y = r) = X.erase x := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨r, hr, hyX, hdist⟩
      refine ⟨?_, hyX⟩
      intro heq
      subst heq
      simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag] at hr
      obtain ⟨⟨a, b⟩, ⟨_, _, hab⟩, hdist'⟩ := hr
      rw [dist_self] at hdist
      exact hab (dist_eq_zero.mp (hdist'.trans hdist.symm))
    · rintro ⟨hyx, hyX⟩
      refine ⟨dist x y, ?_, hyX, rfl⟩
      simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag]
      exact ⟨(x, y), ⟨hx, hyX, Ne.symm hyx⟩, rfl⟩
  rw [hEq, Finset.card_erase_of_mem hx]

lemma mem_distanceSet_pos {X : Finset ℝ²} {r : ℝ} (hr : r ∈ distanceSet X) : 0 < r := by
  simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag] at hr
  obtain ⟨⟨a, b⟩, ⟨_, _, hab⟩, rfl⟩ := hr
  exact dist_pos.mpr hab

lemma card_sub_one_le_two_mul_distinctDistances {X : Finset ℝ²} (hV : IsValid X)
    (hne : X.Nonempty) : X.card - 1 ≤ 2 * distinctDistances X := by
  obtain ⟨x, hx⟩ := hne
  rw [isValid_iff_sphereCount_le_two] at hV
  have hsum := sum_sphereCount_eq X hx
  have hle : ∑ r ∈ distanceSet X, sphereCount X x r ≤ ∑ _r ∈ distanceSet X, 2 :=
    Finset.sum_le_sum fun r hr => hV x hx r (mem_distanceSet_pos hr)
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm] at hle
  exact hle

lemma closedDiskCount_eq_one_add_sum (X : Finset ℝ²) {x : ℝ²} (hx : x ∈ X) {R : ℝ} (hR : 0 ≤ R) :
    closedDiskCount X x R =
      1 + ∑ r ∈ (distanceSet X).filter (· ≤ R), sphereCount X x r := by
  classical
  have hdisj : ∑ r ∈ (distanceSet X).filter (· ≤ R), sphereCount X x r =
      (((distanceSet X).filter (· ≤ R)).biUnion (fun r => X.filter fun y => dist x y = r)).card := by
    unfold sphereCount
    rw [Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
  rw [hdisj]
  have hEq : X.filter (fun y => dist y x ≤ R) =
      insert x (((distanceSet X).filter (· ≤ R)).biUnion (fun r => X.filter fun y => dist x y = r)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro ⟨hyX, hdy⟩
      by_cases hyx : y = x
      · exact Or.inl hyx
      · refine Or.inr ⟨dist x y, ⟨?_, by rwa [dist_comm]⟩, hyX, rfl⟩
        simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag]
        exact ⟨(x, y), ⟨hx, hyX, Ne.symm hyx⟩, rfl⟩
    · rintro (rfl | ⟨r, ⟨_, hrR⟩, hyX, hdist⟩)
      · exact ⟨hx, by simpa using hR⟩
      · exact ⟨hyX, by rw [dist_comm, hdist]; exact hrR⟩
  have hx_not_mem : x ∉ ((distanceSet X).filter (· ≤ R)).biUnion (fun r => X.filter fun y => dist x y = r) := by
    simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and]
    intro r hr _ hdist
    have hpos := mem_distanceSet_pos hr.1
    rw [dist_self] at hdist
    linarith
  unfold closedDiskCount
  rw [hEq, Finset.card_insert_of_notMem hx_not_mem, add_comm]

/-- Lemma 3.1 (equal disk counts): under `(A2)`, `| |X ∩ B(x,R)| - |X ∩ B(y,R)| | ≤ k`
where `k = 2 D - n + 1`. -/
lemma lem_disk {X : Finset ℝ²} (hV : IsValid X) {x y : ℝ²} (hx : x ∈ X) (hy : y ∈ X)
    {R : ℝ} (hR : 0 ≤ R) :
    |(closedDiskCount X x R : ℝ) - (closedDiskCount X y R : ℝ)| ≤
      2 * (distinctDistances X : ℝ) - (X.card : ℝ) + 1 := by
  classical
  have hV' := (isValid_iff_sphereCount_le_two X).mp hV
  let δ : ℝ² → ℕ := fun p => ∑ r ∈ (distanceSet X).filter (· ≤ R), (2 - sphereCount X p r)
  have hδ_le : ∀ p ∈ X, δ p ≤ 2 * distinctDistances X + 1 - X.card := by
    intro p hp
    have hsub : δ p ≤ ∑ r ∈ distanceSet X, (2 - sphereCount X p r) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hsum_add : (∑ r ∈ distanceSet X, (2 - sphereCount X p r)) +
        (∑ r ∈ distanceSet X, sphereCount X p r) = 2 * distinctDistances X := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r ∈ distanceSet X, (2 - sphereCount X p r) + sphereCount X p r = 2 := by
        intro r hr
        exact Nat.sub_add_cancel (hV' p hp r (mem_distanceSet_pos hr))
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    rw [sum_sphereCount_eq X hp] at hsum_add
    have hcard_pos : 1 ≤ X.card := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  have hid : ∀ p ∈ X, closedDiskCount X p R + δ p =
      1 + 2 * ((distanceSet X).filter (· ≤ R)).card := by
    intro p hp
    rw [closedDiskCount_eq_one_add_sum X hp hR, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    have : ∀ r ∈ (distanceSet X).filter (· ≤ R),
        sphereCount X p r + (2 - sphereCount X p r) = 2 := by
      intro r hr
      exact Nat.add_sub_of_le (hV' p hp r (mem_distanceSet_pos (Finset.mem_filter.mp hr).1))
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_pos : 1 ≤ X.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hle_D := card_sub_one_le_two_mul_distinctDistances hV ⟨x, hx⟩
  have hkx := hδ_le x hx
  have hky := hδ_le y hy
  have hidx := hid x hx
  have hidy := hid y hy
  have hdiff : (closedDiskCount X x R : ℝ) - (closedDiskCount X y R : ℝ) =
      (δ y : ℝ) - (δ x : ℝ) := by
    have h1 : (closedDiskCount X x R : ℝ) + (δ x : ℝ) =
        (closedDiskCount X y R : ℝ) + (δ y : ℝ) := by
      exact_mod_cast hidx.trans hidy.symm
    linarith
  rw [hdiff, abs_le]
  have hkxR : (δ x : ℝ) ≤ 2 * (distinctDistances X : ℝ) - (X.card : ℝ) + 1 := by
    have : (δ x : ℝ) ≤ ((2 * distinctDistances X + 1 - X.card : ℕ) : ℝ) := by exact_mod_cast hkx
    have hsub : ((2 * distinctDistances X + 1 - X.card : ℕ) : ℝ) =
        2 * (distinctDistances X : ℝ) + 1 - (X.card : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    linarith
  have hkyR : (δ y : ℝ) ≤ 2 * (distinctDistances X : ℝ) - (X.card : ℝ) + 1 := by
    have : (δ y : ℝ) ≤ ((2 * distinctDistances X + 1 - X.card : ℕ) : ℝ) := by exact_mod_cast hky
    have hsub : ((2 * distinctDistances X + 1 - X.card : ℕ) : ℝ) =
        2 * (distinctDistances X : ℝ) + 1 - (X.card : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    linarith
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (δ x), Nat.cast_nonneg (α := ℝ) (δ y)]

/-! ### Energy lower bound (Lemma 3.5) -/

lemma distEnergy_eq_sum_sq (X : Finset ℝ²) :
    distEnergy X = ∑ r ∈ distanceSet X, (∑ x ∈ X, sphereCount X x r) ^ 2 := by
  classical
  have hcard_fiber : ∀ r ∈ distanceSet X,
      (X.offDiag.filter fun p => dist p.1 p.2 = r).card = ∑ x ∈ X, sphereCount X x r := by
    intro r hr
    have hrpos := mem_distanceSet_pos hr
    have hEq : X.offDiag.filter (fun p => dist p.1 p.2 = r) =
        X.biUnion (fun x => (X.filter fun y => dist x y = r).image fun y => (x, y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy, hxy⟩, hd⟩
        exact ⟨x, hx, y, ⟨hy, hd⟩, rfl, rfl⟩
      · rintro ⟨x', hx', y', ⟨hy', hd⟩, rfl, rfl⟩
        refine ⟨⟨hx', hy', ?_⟩, hd⟩
        intro heq; subst heq; rw [dist_self] at hd; linarith
    rw [hEq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      rfl
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image, Finset.mem_filter] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact hne (Prod.mk.inj heq).1.symm
  unfold distEnergy
  have hpart : ((X.offDiag ×ˢ X.offDiag).filter fun pq => dist pq.1.1 pq.1.2 = dist pq.2.1 pq.2.2) =
      (distanceSet X).biUnion (fun r =>
        (X.offDiag.filter fun p => dist p.1 p.2 = r) ×ˢ
        (X.offDiag.filter fun q => dist q.1 q.2 = r)) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hp, hq⟩, hd⟩
      refine ⟨dist p.1 p.2, ?_, ⟨hp, rfl⟩, ⟨hq, hd.symm⟩⟩
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    · rintro ⟨r, _, ⟨hp, hdp⟩, ⟨hq, hdq⟩⟩
      exact ⟨⟨hp, hq⟩, hdp.trans hdq.symm⟩
  rw [hpart, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.card_product, hcard_fiber r hr, sq]
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    simp only [Finset.mem_product, Finset.mem_filter] at hpq₁ hpq₂
    exact hne (hpq₁.1.2.symm.trans hpq₂.1.2)

/-- Lemma 3.5 (energy lower bound): `n² (n - 1)² ≤ D * E`. -/
lemma lem_Elow (X : Finset ℝ²) :
    ((X.card : ℝ) ^ 2 * ((X.card : ℝ) - 1) ^ 2) ≤
      (distinctDistances X : ℝ) * (distEnergy X : ℝ) := by
  classical
  by_cases hX : X.card = 0
  · simp [hX]; positivity
  have hsum : ∑ r ∈ distanceSet X, (∑ x ∈ X, sphereCount X x r : ℝ) =
      (X.card : ℝ) * ((X.card : ℝ) - 1) := by
    have hnat : ∑ r ∈ distanceSet X, ∑ x ∈ X, sphereCount X x r = X.card * (X.card - 1) := by
      rw [Finset.sum_comm]
      have : ∀ x ∈ X, ∑ r ∈ distanceSet X, sphereCount X x r = X.card - 1 :=
        fun x hx => sum_sphereCount_eq X hx
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have hpos : 1 ≤ X.card := Nat.pos_of_ne_zero hX
    calc (∑ r ∈ distanceSet X, (∑ x ∈ X, sphereCount X x r : ℝ))
        = ((∑ r ∈ distanceSet X, ∑ x ∈ X, sphereCount X x r : ℕ) : ℝ) := by push_cast; rfl
      _ = ((X.card * (X.card - 1) : ℕ) : ℝ) := by rw [hnat]
      _ = (X.card : ℝ) * ((X.card : ℝ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
  let f : ℝ → ℝ := fun r => (∑ x ∈ X, sphereCount X x r : ℝ)
  have hcs : (∑ r ∈ distanceSet X, f r) ^ 2 ≤
      ((distanceSet X).card : ℝ) * ∑ r ∈ distanceSet X, f r ^ 2 := by
    have hnn : 0 ≤ ∑ a ∈ distanceSet X, ∑ b ∈ distanceSet X, (f a - f b) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hexp : ∑ a ∈ distanceSet X, ∑ b ∈ distanceSet X, (f a - f b) ^ 2 =
        2 * ((distanceSet X).card : ℝ) * (∑ a ∈ distanceSet X, f a ^ 2) -
        2 * (∑ a ∈ distanceSet X, f a) ^ 2 := by
      have hsub : ∀ a b : ℝ, (f a - f b) ^ 2 = f a ^ 2 - 2 * (f a * f b) + f b ^ 2 := fun a b => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  rw [show ∑ r ∈ distanceSet X, f r = (X.card : ℝ) * ((X.card : ℝ) - 1) from hsum] at hcs
  have hE : (distEnergy X : ℝ) = ∑ r ∈ distanceSet X, f r ^ 2 := by
    rw [distEnergy_eq_sum_sq]
    push_cast
    rfl
  rw [hE]
  calc (X.card : ℝ) ^ 2 * ((X.card : ℝ) - 1) ^ 2
      = ((X.card : ℝ) * ((X.card : ℝ) - 1)) ^ 2 := by ring
    _ ≤ ((distanceSet X).card : ℝ) * ∑ r ∈ distanceSet X, f r ^ 2 := hcs

/-! ### Angular distance on `𝕋 = ℝ / 2πℤ` and Polygon structure (Lemma 3.2) -/

/-- Argument in `Real.Angle = ℝ / 2πℤ`. -/
noncomputable def angOf (p : ℝ²) : Real.Angle :=
  (Complex.arg (e2c p) : Real.Angle)

/-- Geodesic distance on `𝕋 = ℝ / 2πℤ` (smaller arc length in `[0, π]`). -/
noncomputable def distT (α β : Real.Angle) : ℝ :=
  |(α - β).toReal|

lemma distT_nonneg (α β : Real.Angle) : 0 ≤ distT α β := abs_nonneg _

lemma distT_le_pi (α β : Real.Angle) : distT α β ≤ Real.pi :=
  Real.Angle.abs_toReal_le_pi _

lemma distT_comm (α β : Real.Angle) : distT α β = distT β α := by
  unfold distT
  rw [← neg_sub, Real.Angle.abs_toReal_neg]

lemma abs_toReal_coe_le_abs (x : ℝ) : |((x : ℝ) : Real.Angle).toReal| ≤ |x| := by
  by_cases hx : |x| ≤ Real.pi
  · rw [abs_le] at hx
    by_cases heq : x = -Real.pi
    · rw [heq, Real.Angle.coe_neg, Real.Angle.neg_coe_pi, Real.Angle.toReal_pi, abs_neg,
        abs_of_pos Real.pi_pos]
    · have htr : ((x : ℝ) : Real.Angle).toReal = x :=
        Real.Angle.toReal_coe_eq_self_iff.mpr ⟨lt_of_le_of_ne hx.1 (Ne.symm heq), hx.2⟩
      rw [htr]
  · push Not at hx
    exact le_trans (Real.Angle.abs_toReal_le_pi _) (le_of_lt hx)

lemma distT_triangle (α β γ : Real.Angle) : distT α γ ≤ distT α β + distT β γ := by
  unfold distT
  have heq : α - γ = (((α - β).toReal + (β - γ).toReal : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_toReal]; abel
  rw [heq]
  exact le_trans (abs_toReal_coe_le_abs _) (abs_add_le _ _)

lemma distT_add_right (α β γ : Real.Angle) : distT (α + γ) (β + γ) = distT α β := by
  unfold distT; congr 2; abel

lemma distT_add_left (α β γ : Real.Angle) : distT (γ + α) (γ + β) = distT α β := by
  unfold distT; congr 2; abel

lemma abs_sin_half_le_and_ge (x : ℝ) (hx : |x| ≤ Real.pi) :
    |x| / Real.pi ≤ |Real.sin (x / 2)| ∧ |Real.sin (x / 2)| ≤ |x| / 2 := by
  have h1 : |x / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlow : (2 / Real.pi) * |x / 2| ≤ |Real.sin (x / 2)| := by
    have hmul := Real.mul_le_sin (abs_nonneg (x / 2)) h1
    rcases le_or_gt 0 (x / 2) with h | h
    · rw [abs_of_nonneg h] at hmul ⊢
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_of_nonneg h]))]
      exact hmul
    · rw [abs_of_neg h] at hmul ⊢
      have hsn : Real.sin (-(x / 2)) = -Real.sin (x / 2) := Real.sin_neg (x / 2)
      have hpos : 0 < Real.sin (-(x / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith [abs_of_neg h, Real.pi_pos])
      rw [abs_of_neg (by linarith), ← hsn]
      exact hmul
  have hup : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlow hup
  constructor
  · have : (2 / Real.pi) * (|x| / 2) = |x| / Real.pi := by field_simp [Real.pi_ne_zero]
    linarith
  · exact hup

/-- Norm difference between two unit complex numbers and their angle distance. -/
lemma norm_exp_sub_exp (α β : ℝ) :
    ‖Complex.exp (↑α * Complex.I) - Complex.exp (↑β * Complex.I)‖ =
      2 * |Real.sin (((α : Real.Angle) - (β : Real.Angle)).toReal / 2)| := by
  set θ : ℝ := ((α : Real.Angle) - (β : Real.Angle)).toReal
  have hcos : Real.cos θ = Real.cos (α - β) := by
    rw [Real.Angle.cos_toReal, ← Real.Angle.coe_sub, Real.Angle.cos_coe]
  have hnorm_sq : ‖Complex.exp (↑α * Complex.I) - Complex.exp (↑β * Complex.I)‖ ^ 2 =
      2 - 2 * Real.cos (α - β) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have h1 := Real.cos_sq_add_sin_sq α
    have h2 := Real.cos_sq_add_sin_sq β
    have h3 := Real.cos_sub α β
    nlinarith
  have htrig : 2 - 2 * Real.cos θ = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2t : 2 * (θ / 2) = θ := by ring
      have h1 := Real.cos_two_mul (θ / 2)
      rw [h2t] at h1
      have h2 := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    rw [hdouble, mul_pow, sq_abs]
    ring
  rw [← hcos, htrig] at hnorm_sq
  have hnn1 : 0 ≤ ‖Complex.exp (↑α * Complex.I) - Complex.exp (↑β * Complex.I)‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  nlinarith

/-- If `‖v‖ = 1` and `dist x v ≤ h ≤ 1/2`, then `1 - h ≤ ‖x‖ ≤ 1 + h` and `distT (angOf x) (angOf v) ≤ 2 * h`. -/
lemma norm_and_ang_of_near_unit {x v : ℝ²} {h : ℝ} (hv : ‖v‖ = 1) (hd : dist x v ≤ h)
    (hh : h ≤ 1 / 2) :
    1 - h ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + h ∧ distT (angOf x) (angOf v) ≤ 2 * h := by
  have hnx_low : 1 - h ≤ ‖x‖ := by
    have := norm_sub_norm_le v x
    rw [hv, ← dist_eq_norm, dist_comm] at this
    linarith
  have hnx_up : ‖x‖ ≤ 1 + h := by
    have := norm_sub_norm_le x v
    rw [hv, ← dist_eq_norm] at this
    linarith
  refine ⟨hnx_low, hnx_up, ?_⟩
  have hnx_pos : 0 < ‖x‖ := by linarith
  have hx_ne : e2c x ≠ 0 := by
    intro h0; rw [← norm_e2c, h0, norm_zero] at hnx_pos; exact lt_irrefl 0 hnx_pos
  have hv_ne : e2c v ≠ 0 := by
    intro h0; have := norm_e2c v; rw [h0, norm_zero, hv] at this; norm_num at this
  -- Angle bound: `‖x/‖x‖ - v‖ ≤ 2h`? Even sharper: `sin(α) = dist(x, ray(v)) / ‖x‖ ≤ h / (1 - h)`...
  -- Wait: for any unit vectors u = x/‖x‖ and v, ‖u - v‖ = ‖(x - v) + (1 - ‖x‖)u‖ ≤ 2h?
  -- Wait: that gives distT ≤ π * h; to get ≤ 2h, use sin(distT) ≤ h (closest point on ray to x is ‖x‖ cos Δ v)!
  -- Specifically: `‖x - v‖² = ‖x‖² + 1 - 2‖x‖ cos Δ = (‖x‖ - cos Δ)² + sin² Δ ≥ sin² Δ`!
  -- And `cos Δ ≥ (‖x‖² + 1 - h²) / (2‖x‖) ≥ (1/4 + 1 - 1/4)/2 > 0`, so `Δ ≤ π/2`, and `Δ ≤ (π/2) sin Δ ≤ (π/2) h ≤ 2 h`!
  set Δ := distT (angOf x) (angOf v)
  have hΔ_nn : 0 ≤ Δ := distT_nonneg _ _
  have hΔ_pi : Δ ≤ Real.pi := distT_le_pi _ _
  have hcos_eq : Real.cos Δ = Real.cos (Complex.arg (e2c x) - Complex.arg (e2c v)) := by
    unfold Δ distT angOf
    rw [Real.cos_abs, Real.Angle.cos_toReal, ← Real.Angle.coe_sub, Real.Angle.cos_coe]
  have hlaw : dist x v ^ 2 = ‖x‖ ^ 2 + 1 - 2 * ‖x‖ * Real.cos Δ := by
    rw [← dist_e2c, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    have hx_pol := Complex.norm_mul_exp_arg_mul_I (e2c x)
    have hv_pol := Complex.norm_mul_exp_arg_mul_I (e2c v)
    rw [norm_e2c] at hx_pol hv_pol
    rw [hv, Complex.ofReal_one, one_mul] at hv_pol
    have hxre : (e2c x).re = ‖x‖ * Real.cos (Complex.arg (e2c x)) := by
      have := congrArg Complex.re hx_pol
      simpa [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
    have hxim : (e2c x).im = ‖x‖ * Real.sin (Complex.arg (e2c x)) := by
      have := congrArg Complex.im hx_pol
      simpa [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
    have hvre : (e2c v).re = Real.cos (Complex.arg (e2c v)) := by
      have := congrArg Complex.re hv_pol
      simpa [Complex.exp_ofReal_mul_I_re] using this.symm
    have hvim : (e2c v).im = Real.sin (Complex.arg (e2c v)) := by
      have := congrArg Complex.im hv_pol
      simpa [Complex.exp_ofReal_mul_I_im] using this.symm
    simp only [Complex.sub_re, Complex.sub_im, hxre, hxim, hvre, hvim]
    rw [hcos_eq, Real.cos_sub]
    have hsc1 := Real.cos_sq_add_sin_sq (Complex.arg (e2c x))
    have hsc2 := Real.cos_sq_add_sin_sq (Complex.arg (e2c v))
    nlinarith
  have hsin_sq : Real.sin Δ ^ 2 ≤ h ^ 2 := by
    have hsc := Real.cos_sq_add_sin_sq Δ
    have hd2 : dist x v ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := v)]) hd
    nlinarith [sq_nonneg (‖x‖ - Real.cos Δ)]
  have hcos_pos : 0 ≤ Real.cos Δ := by
    have hd2 : dist x v ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := v)]) hd
    have h1 : 2 * ‖x‖ * Real.cos Δ = ‖x‖ ^ 2 + 1 - dist x v ^ 2 := by linarith
    have h2 : 0 ≤ ‖x‖ ^ 2 + 1 - dist x v ^ 2 := by nlinarith
    nlinarith
  have hΔ_half : Δ ≤ Real.pi / 2 := by
    by_contra hgt
    push Not at hgt
    have hneg : Real.cos Δ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
    -- Wait: if Δ = π then cos π = -1 < 0 too!
    linarith
  have hsin_le : Real.sin Δ ≤ h := by
    have hnn : 0 ≤ Real.sin Δ := Real.sin_nonneg_of_nonneg_of_le_pi hΔ_nn (by linarith [Real.pi_pos])
    have hh_nn : 0 ≤ h := le_trans dist_nonneg hd
    nlinarith
  have hmul := Real.mul_le_sin hΔ_nn hΔ_half
  have hpi4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have hΔ_le : Δ ≤ (Real.pi / 2) * h := by
    have : (2 / Real.pi) * Δ ≤ h := le_trans hmul hsin_le
    have hpi_pos := Real.pi_pos
    have : Δ ≤ (Real.pi / 2) * ((2 / Real.pi) * Δ) := by
      field_simp [ne_of_gt hpi_pos]; linarith
    nlinarith
  nlinarith [le_trans dist_nonneg hd]

/-- Counting vertices of `V_n` whose angle falls in a closed arc `{θ | distT θ α₀ ≤ r}`. -/
lemma card_unitPolygonVert_in_arc (n : ℕ) (hn : 1 ≤ n) (α₀ : Real.Angle) {r : ℝ} (hr : 0 ≤ r) :
    ((Finset.univ.filter fun j : Fin n => distT (angOf (unitPolygonVert n j)) α₀ ≤ r).card : ℝ) ≤
      (n : ℝ) * (2 * r) / (2 * Real.pi) + 1 := by
  classical
  have hpi_pos := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hrpi : Real.pi ≤ r
  · calc ((Finset.univ.filter fun j : Fin n => distT (angOf (unitPolygonVert n j)) α₀ ≤ r).card : ℝ)
        ≤ (Finset.univ (α := Fin n)).card := by exact_mod_cast Finset.card_filter_le _ _
      _ = (n : ℝ) := by simp
      _ ≤ (n : ℝ) * (2 * r) / (2 * Real.pi) + 1 := by
          have h1 : 1 ≤ (2 * r) / (2 * Real.pi) := by
            rw [one_le_div (by positivity)]; linarith
          rw [mul_div_assoc]; nlinarith
  push Not at hrpi
  set S := Finset.univ.filter fun j : Fin n => distT (angOf (unitPolygonVert n j)) α₀ ≤ r
  have hang_vert : ∀ j : Fin n, angOf (unitPolygonVert n j) = ((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : Real.Angle) := by
    intro j
    unfold angOf unitPolygonVert regPolygonVerts
    simp only [zero_add, one_smul, e2c_c2e, zero_add]
    rw [Complex.arg_exp_mul_I]
    exact Real.Angle.coe_toReal ((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : Real.Angle)
  let a₀ : ℝ := α₀.toReal
  have ha₀ : (a₀ : Real.Angle) = α₀ := Real.Angle.coe_toReal α₀
  have hex_m : ∀ j : Fin n, ∃ m : ℤ,
      2 * Real.pi * (j : ℝ) / (n : ℝ) - a₀ - 2 * Real.pi * (m : ℝ) =
        (angOf (unitPolygonVert n j) - α₀).toReal := by
    intro j
    have heq : (((2 * Real.pi * (j : ℝ) / (n : ℝ) - a₀ : ℝ) : Real.Angle)) =
        ((angOf (unitPolygonVert n j) - α₀).toReal : Real.Angle) := by
      rw [Real.Angle.coe_toReal, Real.Angle.coe_sub, ha₀, hang_vert]
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at heq
    obtain ⟨m, hm⟩ := heq
    refine ⟨m, ?_⟩
    linarith
  choose m hm using hex_m
  let f : Fin n → ℤ := fun j => (j : ℤ) - (n : ℤ) * m j
  have hf_inj : Set.InjOn f (S : Set (Fin n)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hd₁ : |(angOf (unitPolygonVert n j₁) - α₀).toReal| ≤ r := (Finset.mem_filter.mp hj₁).2
    have hd₂ : |(angOf (unitPolygonVert n j₂) - α₀).toReal| ≤ r := (Finset.mem_filter.mp hj₂).2
    have heqR : (j₁ : ℝ) - (n : ℝ) * (m j₁ : ℝ) = (j₂ : ℝ) - (n : ℝ) * (m j₂ : ℝ) := by
      exact_mod_cast heq
    have hdiff_mod : (j₁ : ℤ) ≡ (j₂ : ℤ) [ZMOD (n : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨m j₂ - m j₁, ?_⟩
      linarith [heq]
    have hnat : j₁.val % n = j₂.val % n := by
      have h1 : ((j₁.val : ℤ) % (n : ℤ)) = ((j₂.val : ℤ) % (n : ℤ)) := hdiff_mod
      exact_mod_cast h1
    rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hnat
    exact Fin.ext hnat
  let lo : ℤ := ⌈(n : ℝ) * (a₀ - r) / (2 * Real.pi)⌉
  let hi : ℤ := ⌊(n : ℝ) * (a₀ + r) / (2 * Real.pi)⌋
  have hf_mem : ∀ j ∈ S, f j ∈ Finset.Icc lo hi := by
    intro j hj
    have hd : |(angOf (unitPolygonVert n j) - α₀).toReal| ≤ r := (Finset.mem_filter.mp hj).2
    rw [abs_le] at hd
    rw [← hm j] at hd
    have hval : ((f j : ℤ) : ℝ) * (2 * Real.pi) / (n : ℝ) - a₀ =
        2 * Real.pi * (j : ℝ) / (n : ℝ) - a₀ - 2 * Real.pi * (m j : ℝ) := by
      simp only [f, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      field_simp [ne_of_gt hn_pos]
      ring
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.ceil_le]
      have : a₀ - r ≤ ((f j : ℤ) : ℝ) * (2 * Real.pi) / (n : ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left this (le_of_lt hn_pos)
      field_simp [ne_of_gt hn_pos] at this
      linarith
    · rw [Int.le_floor]
      have : ((f j : ℤ) : ℝ) * (2 * Real.pi) / (n : ℝ) ≤ a₀ + r := by linarith
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left this (le_of_lt hn_pos)
      field_simp [ne_of_gt hn_pos] at this
      linarith
  have hcard_le : S.card ≤ (Finset.Icc lo hi).card :=
    Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hIcc : ((Finset.Icc lo hi).card : ℝ) ≤ (n : ℝ) * (2 * r) / (2 * Real.pi) + 1 := by
    rw [Int.card_Icc]
    by_cases hle : hi + 1 - lo ≤ 0
    · rw [Int.toNat_of_nonpos hle, Nat.cast_zero]
      positivity
    · push Not at hle
      have hcast : ((Int.toNat (hi + 1 - lo) : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
        have hZ : ((Int.toNat (hi + 1 - lo) : ℕ) : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg (le_of_lt hle)
        have hR : (((Int.toNat (hi + 1 - lo) : ℕ) : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by exact_mod_cast hZ
        push_cast at hR
        exact hR
      rw [hcast]
      have hlo : (n : ℝ) * (a₀ - r) / (2 * Real.pi) ≤ (lo : ℝ) := Int.le_ceil _
      have hhi : (hi : ℝ) ≤ (n : ℝ) * (a₀ + r) / (2 * Real.pi) := Int.floor_le _
      have hsub : (n : ℝ) * (a₀ + r) / (2 * Real.pi) - (n : ℝ) * (a₀ - r) / (2 * Real.pi) =
          (n : ℝ) * (2 * r) / (2 * Real.pi) := by ring
      linarith
  exact le_trans (by exact_mod_cast hcard_le) hIcc

open Classical in
/-- Arc count bound for any point set `X` within `h ≤ 1/2` of `V_n` via a bijection `φ : X ≃ Fin n`. -/
lemma card_in_arc_of_near_polygon {X : Finset ℝ²} {h : ℝ} (hh : h ≤ 1 / 2)
    (φ : X ≃ Fin X.card)
    (hdist : ∀ x : X, dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ h)
    (α₀ : Real.Angle) {r : ℝ} (hr : 0 ≤ r) :
    ((X.filter fun x => distT (angOf x) α₀ ≤ r).card : ℝ) ≤
      (X.card : ℝ) * (2 * r + 4 * h) + 1 := by
  by_cases hX : X.card = 0
  · simp [Finset.card_eq_zero.mp hX]
  have hn : 1 ≤ X.card := Nat.pos_of_ne_zero hX
  have hh_nn : 0 ≤ h := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hn
    exact le_trans dist_nonneg (hdist ⟨x, hx⟩)
  have hnorm_v : ∀ j : Fin X.card, ‖unitPolygonVert X.card j‖ = 1 := by
    intro j
    unfold unitPolygonVert regPolygonVerts
    simp only [zero_add, one_smul, norm_c2e]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (j : ℝ) / (X.card : ℝ))
  let S := X.filter fun x => distT (angOf x) α₀ ≤ r
  let T := Finset.univ.filter fun j : Fin X.card =>
    distT (angOf (unitPolygonVert X.card j)) α₀ ≤ r + 2 * h
  have hcard : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ X then φ ⟨x, hx⟩ else ⟨0, hn⟩) ?_ ?_
    · intro x hx
      have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
      have hxr : distT (angOf x) α₀ ≤ r := (Finset.mem_filter.mp hx).2
      simp only [hxX, dite_true, Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hna := norm_and_ang_of_near_unit (hnorm_v (φ ⟨x, hxX⟩)) (hdist ⟨x, hxX⟩) hh
      calc distT (angOf (unitPolygonVert X.card (φ ⟨x, hxX⟩))) α₀
          ≤ distT (angOf (unitPolygonVert X.card (φ ⟨x, hxX⟩))) (angOf x) + distT (angOf x) α₀ :=
            distT_triangle _ _ _
        _ = distT (angOf x) (angOf (unitPolygonVert X.card (φ ⟨x, hxX⟩))) + distT (angOf x) α₀ := by
            rw [distT_comm]
        _ ≤ 2 * h + r := add_le_add hna.2.2 hxr
        _ = r + 2 * h := add_comm _ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁X : x₁ ∈ X := (Finset.mem_filter.mp hx₁).1
      have hx₂X : x₂ ∈ X := (Finset.mem_filter.mp hx₂).1
      simp only [hx₁X, hx₂X, dite_true] at heq
      exact congrArg Subtype.val (φ.injective heq)
  have hT := card_unitPolygonVert_in_arc X.card hn α₀ (r := r + 2 * h) (by linarith)
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  calc (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
    _ ≤ (X.card : ℝ) * (2 * (r + 2 * h)) / (2 * Real.pi) + 1 := hT
    _ ≤ (X.card : ℝ) * (2 * r + 4 * h) + 1 := by
        have hnn : 0 ≤ (X.card : ℝ) * (2 * r + 4 * h) := by positivity
        have hdiv : (X.card : ℝ) * (2 * (r + 2 * h)) / (2 * Real.pi) ≤ (X.card : ℝ) * (2 * r + 4 * h) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith

/-- Normalization by a similarity: a bijection of `X` onto a regular `n`-gon centred at the
centroid with circumradius `diam X / 2`, within `B`, becomes a bijection of the normalized set
(diameter `2`, centroid `0`) onto `V_n` within `(2 / diam X) * B`. -/
lemma normalize_polygon {X : Finset ℝ²} (hn : 3 ≤ X.card) {θ₀ B : ℝ} (φ₀ : X ≃ Fin X.card)
    (hφ₀ : ∀ x : X, dist (x : ℝ²)
      (regPolygonVerts (centroid X) (Metric.diam (X : Set ℝ²) / 2) θ₀ X.card (φ₀ x)) ≤ B) :
    ∃ (s : Similarity) (φ : (X.image s.apply) ≃ Fin X.card),
      Metric.diam ((X.image s.apply : Finset ℝ²) : Set ℝ²) = 2 ∧
      centroid (X.image s.apply) = 0 ∧
      ∀ x : X.image s.apply,
        dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ 2 / Metric.diam (X : Set ℝ²) * B := by
  classical
  -- Diameter of X is positive because |X| ≥ 3
  have hL_pos : 0 < Metric.diam (X : Set ℝ²) := by
    have h2 : 1 < X.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    exact lt_of_lt_of_le (dist_pos.mpr hab) (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded ha hb)
  set L : ℝ := Metric.diam (X : Set ℝ²)
  set b : ℝ² := centroid X
  -- Similarity: translate b to 0, scale by 2/L, rotate by -θ₀
  let u : ℂ := Complex.exp (↑(-θ₀) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (-θ₀)
  let s : Similarity :=
    { scale := 2 / L
      hscale := div_pos (by norm_num) hL_pos
      rot := u
      hrot := hu
      trans := -((2 / L : ℝ) : ℂ) * u * e2c b }
  -- Similarity maps X onto X'
  let X' : Finset ℝ² := X.image s.apply
  have hcard' : X'.card = X.card := s.image_card X
  -- Build bijection φ : X' ≃ Fin X.card via s.inv
  let e : X' ≃ X :=
    { toFun := fun x => ⟨s.inv.apply x.1, by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp x.2
        rw [← hyx, s.apply_inv_left]; exact hy⟩
      invFun := fun y => ⟨s.apply y.1, Finset.mem_image_of_mem s.apply y.2⟩
      left_inv := fun x => Subtype.ext (s.apply_inv_right x.1)
      right_inv := fun y => Subtype.ext (s.apply_inv_left y.1) }
  refine ⟨s, e.trans φ₀, ?_, ?_, ?_⟩
  · -- Diameter of X' is 2
    have hdiam : Metric.diam (X' : Set ℝ²) = s.scale * Metric.diam (X : Set ℝ²) := by
      have hne : (X : Set ℝ²).Nonempty := Finset.card_pos.mp (by omega)
      have hbdd : Bornology.IsBounded (X : Set ℝ²) := X.finite_toSet.isBounded
      have hbdd' : Bornology.IsBounded (X' : Set ℝ²) := X'.finite_toSet.isBounded
      apply le_antisymm
      · apply Metric.diam_le_of_forall_dist_le (mul_nonneg (le_of_lt s.hscale) Metric.diam_nonneg)
        intro p hp q hq
        simp only [X', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp hq
        obtain ⟨x, hx, rfl⟩ := hp
        obtain ⟨y, hy, rfl⟩ := hq
        rw [s.dist_apply]
        exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbdd hx hy) (le_of_lt s.hscale)
      · rw [← le_div_iff₀' s.hscale]
        apply Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg (le_of_lt s.hscale))
        intro x hx y hy
        rw [le_div_iff₀' s.hscale, ← s.dist_apply]
        exact Metric.dist_le_diam_of_mem hbdd'
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem s.apply hx))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem s.apply hy))
    rw [hdiam]
    show (2 / L) * L = 2
    exact div_mul_cancel₀ 2 (ne_of_gt hL_pos)
  · -- Centroid of X' is 0
    unfold centroid
    rw [hcard', Finset.sum_image (fun _ _ _ _ h => s.apply_injective h)]
    apply e2c_injective
    rw [e2c_zero, e2c_smul]
    have hsum_e2c : e2c (∑ x ∈ X, s.apply x) = ∑ x ∈ X, e2c (s.apply x) :=
      map_sum e2cLIE (fun x => s.apply x) X
    rw [hsum_e2c]
    have hsum_b : ∑ x ∈ X, e2c x = (X.card : ℂ) * e2c b := by
      have hb : e2c b = ((X.card : ℂ)⁻¹) * ∑ x ∈ X, e2c x := by
        unfold b centroid
        rw [e2c_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
        congr 1
        exact map_sum e2cLIE id X
      rw [hb]
      have hne0 : (X.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne0]
    have hinner : ∑ x ∈ X, e2c (s.apply x) = 0 := by
      calc ∑ x ∈ X, e2c (s.apply x)
          = ∑ x ∈ X, (((2 / L : ℝ) : ℂ) * u * e2c x - ((2 / L : ℝ) : ℂ) * u * e2c b) := by
            apply Finset.sum_congr rfl
            intro x _
            simp [s, Similarity.apply, sub_eq_add_neg]
        _ = ((2 / L : ℝ) : ℂ) * u * (∑ x ∈ X, e2c x) - (X.card : ℂ) * (((2 / L : ℝ) : ℂ) * u * e2c b) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ = 0 := by rw [hsum_b]; ring
    rw [hinner, mul_zero]
  · -- Displacement bound
    intro x
    have hy := hφ₀ (e x)
    have hs_vert : s.apply (regPolygonVerts b (L / 2) θ₀ X.card (φ₀ (e x))) =
        unitPolygonVert X.card (φ₀ (e x)) := by
      unfold Similarity.apply unitPolygonVert regPolygonVerts
      apply e2c_injective
      simp only [s, e2c_c2e, e2c_add, e2c_smul, zero_add, one_smul]
      have hmul_L : ((2 / L : ℝ) : ℂ) * ((L / 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have : (2 / L) * (L / 2) = 1 := by field_simp [ne_of_gt hL_pos]
        rw [this, Complex.ofReal_one]
      have hexp : u * Complex.exp (↑(θ₀ + 2 * Real.pi * ((φ₀ (e x) : Fin X.card) : ℝ) / (X.card : ℝ)) * Complex.I) =
          Complex.exp (↑(2 * Real.pi * ((φ₀ (e x) : Fin X.card) : ℝ) / (X.card : ℝ)) * Complex.I) := by
        simp only [u, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc ((2 / L : ℝ) : ℂ) * u * (e2c b + ((L / 2 : ℝ) : ℂ) *
              Complex.exp (↑(θ₀ + 2 * Real.pi * ((φ₀ (e x) : Fin X.card) : ℝ) / (X.card : ℝ)) * Complex.I)) +
            -((2 / L : ℝ) : ℂ) * u * e2c b
          = ((2 / L : ℝ) : ℂ) * ((L / 2 : ℝ) : ℂ) *
              (u * Complex.exp (↑(θ₀ + 2 * Real.pi * ((φ₀ (e x) : Fin X.card) : ℝ) / (X.card : ℝ)) * Complex.I)) := by ring
        _ = Complex.exp (↑(2 * Real.pi * ((φ₀ (e x) : Fin X.card) : ℝ) / (X.card : ℝ)) * Complex.I) := by
            rw [hmul_L, one_mul, hexp]
    have hx_eq : (x : ℝ²) = s.apply (e x).1 := (s.apply_inv_right x.1).symm
    calc dist (x : ℝ²) (unitPolygonVert X.card ((e.trans φ₀) x))
        = dist (s.apply (e x).1) (s.apply (regPolygonVerts b (L / 2) θ₀ X.card (φ₀ (e x)))) := by
          rw [Equiv.trans_apply, ← hs_vert, ← hx_eq]
      _ = (2 / L) * dist (e x).1 (regPolygonVerts b (L / 2) θ₀ X.card (φ₀ (e x))) := s.dist_apply _ _
      _ ≤ (2 / L) * B :=
          mul_le_mul_of_nonneg_left hy (div_nonneg (by norm_num) (le_of_lt hL_pos))


/-- Lemma 3.2 (polygon structure): applying `HypPTS` and normalizing by a similarity gives
diameter `2`, centroid `0`, and bijection onto `V_n` within `h = 2 * C₀ * (k + 1) / n`. -/
lemma lem_poly (hPTS : HypPTS) :
    ∃ (C₀ : ℝ), 0 < C₀ ∧
      ∀ {X : Finset ℝ²}, IsValid X → 3 ≤ X.card →
      ∃ (s : Similarity) (φ : (X.image s.apply) ≃ Fin X.card),
        Metric.diam ((X.image s.apply : Finset ℝ²) : Set ℝ²) = 2 ∧
        centroid (X.image s.apply) = 0 ∧
        ∀ x : X.image s.apply,
          dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤
            2 * C₀ * (2 * (distinctDistances X : ℝ) - (X.card : ℝ) + 2) / (X.card : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, hpts⟩ := hPTS
  refine ⟨C₀, hC₀, fun {X} hV hn => ?_⟩
  set k : ℝ := 2 * (distinctDistances X : ℝ) - (X.card : ℝ) + 1
  have hk_nn : 0 ≤ k := by
    have hle := card_sub_one_le_two_mul_distinctDistances hV (Finset.card_pos.mp (by omega))
    have hleR : ((X.card - 1 : ℕ) : ℝ) ≤ (2 * distinctDistances X : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_sub (by omega : 1 ≤ X.card), Nat.cast_one] at hleR
    linarith
  have hdisk : ∀ p ∈ X, ∀ q ∈ X, ∀ r ≥ 0,
      (closedDiskCount X p r : ℝ) - (closedDiskCount X q r : ℝ) ≤ k := by
    intro p hp q hq r hr
    exact (abs_le.mp (lem_disk hV hp hq hr)).2
  obtain ⟨θ₀, φ₀, hφ₀⟩ := hpts X k hn hk_nn hdisk
  have hL_pos : 0 < Metric.diam (X : Set ℝ²) := by
    have h2 : 1 < X.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    exact lt_of_lt_of_le (dist_pos.mpr hab) (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded ha hb)
  obtain ⟨s, φ, h1, h2, h3⟩ := normalize_polygon hn φ₀ hφ₀
  refine ⟨s, φ, h1, h2, fun x => (h3 x).trans (le_of_eq ?_)⟩
  have hL := ne_of_gt hL_pos
  calc 2 / Metric.diam (X : Set ℝ²) * (C₀ * Metric.diam (X : Set ℝ²) * (k + 1) / (X.card : ℝ))
      = 2 * C₀ * (k + 1) / (X.card : ℝ) *
          (Metric.diam (X : Set ℝ²) / Metric.diam (X : Set ℝ²)) := by ring
    _ = 2 * C₀ * (k + 1) / (X.card : ℝ) := by rw [div_self hL, mul_one]
    _ = _ := by simp only [k]; ring

/-- `HypPTS` implies its qualitative form `HypPTSq`. -/
lemma hypPTSq_of_hypPTS (hPTS : HypPTS) : HypPTSq := by
  obtain ⟨C₀, hC₀, hpts⟩ := hPTS
  intro δ hδ
  refine ⟨δ / (2 * C₀), by positivity, ⌈2 * C₀ / δ⌉₊, fun P k hN hn hk0 hkη hdisk => ?_⟩
  obtain ⟨θ₀, φ, hφ⟩ := hpts P k hn hk0 hdisk
  refine ⟨θ₀, φ, fun x => (hφ x).trans ?_⟩
  have hn_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast (by omega : 0 < P.card)
  have hNR : 2 * C₀ / δ ≤ (P.card : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have h1 : 2 * C₀ ≤ δ * (P.card : ℝ) := by
    rw [div_le_iff₀ hδ] at hNR; linarith [mul_comm (P.card : ℝ) δ]
  have h2 : 2 * C₀ * k ≤ δ * (P.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hkη (by positivity : (0 : ℝ) ≤ 2 * C₀)
    have e : 2 * C₀ * (δ / (2 * C₀) * (P.card : ℝ)) = δ * (P.card : ℝ) := by
      calc 2 * C₀ * (δ / (2 * C₀) * (P.card : ℝ))
          = δ * (P.card : ℝ) * ((2 * C₀) / (2 * C₀)) := by ring
        _ = δ * (P.card : ℝ) := by rw [div_self (by positivity), mul_one]
    linarith
  have hL := Metric.diam_nonneg (s := (P : Set ℝ²))
  rw [div_le_iff₀ hn_pos]
  have key : C₀ * (k + 1) ≤ δ * (P.card : ℝ) := by linarith
  calc C₀ * Metric.diam (P : Set ℝ²) * (k + 1)
      = Metric.diam (P : Set ℝ²) * (C₀ * (k + 1)) := by ring
    _ ≤ Metric.diam (P : Set ℝ²) * (δ * (P.card : ℝ)) := mul_le_mul_of_nonneg_left key hL
    _ = δ * Metric.diam (P : Set ℝ²) * (P.card : ℝ) := by ring

/-- Lemma 3.2, qualitative form: from `HypPTSq`, for every `δ > 0` there are `η > 0` and `N` such
that a valid `X` with `|X| ≥ N` and `2D - n + 1 ≤ η n` normalizes to diameter `2`, centroid `0`,
and a bijection onto `V_n` within `2 δ`. -/
lemma lem_polyq (hPTSq : HypPTSq) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∃ N : ℕ, ∀ {X : Finset ℝ²}, IsValid X → 3 ≤ X.card → N ≤ X.card →
      2 * (distinctDistances X : ℝ) - (X.card : ℝ) + 1 ≤ η * (X.card : ℝ) →
      ∃ (s : Similarity) (φ : (X.image s.apply) ≃ Fin X.card),
        Metric.diam ((X.image s.apply : Finset ℝ²) : Set ℝ²) = 2 ∧
        centroid (X.image s.apply) = 0 ∧
        ∀ x : X.image s.apply, dist (x : ℝ²) (unitPolygonVert X.card (φ x)) ≤ 2 * δ := by
  classical
  obtain ⟨η, hη, N, hq⟩ := hPTSq δ hδ
  refine ⟨η, hη, N, fun {X} hV hn hN hk => ?_⟩
  set k : ℝ := 2 * (distinctDistances X : ℝ) - (X.card : ℝ) + 1
  have hk_nn : 0 ≤ k := by
    have hle := card_sub_one_le_two_mul_distinctDistances hV (Finset.card_pos.mp (by omega))
    have hleR : ((X.card - 1 : ℕ) : ℝ) ≤ (2 * distinctDistances X : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_sub (by omega : 1 ≤ X.card), Nat.cast_one] at hleR
    linarith
  have hdisk : ∀ p ∈ X, ∀ q ∈ X, ∀ r ≥ 0,
      (closedDiskCount X p r : ℝ) - (closedDiskCount X q r : ℝ) ≤ k := by
    intro p hp q hq r hr
    exact (abs_le.mp (lem_disk hV hp hq hr)).2
  obtain ⟨θ₀, φ₀, hφ₀⟩ := hq X k hN hn hk_nn hk hdisk
  have hL_pos : 0 < Metric.diam (X : Set ℝ²) := by
    have h2 : 1 < X.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    exact lt_of_lt_of_le (dist_pos.mpr hab) (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded ha hb)
  obtain ⟨s, φ, h1, h2, h3⟩ := normalize_polygon hn φ₀ hφ₀
  refine ⟨s, φ, h1, h2, fun x => (h3 x).trans (le_of_eq ?_)⟩
  calc 2 / Metric.diam (X : Set ℝ²) * (δ * Metric.diam (X : Set ℝ²))
      = 2 * δ * (Metric.diam (X : Set ℝ²) / Metric.diam (X : Set ℝ²)) := by ring
    _ = 2 * δ := by rw [div_self (ne_of_gt hL_pos), mul_one]

/-! ### Few points on conics (Lemma 3.4) -/

/-- Pullback of a 2-variable polynomial under an affine map `p ↦ (a₀₀ p₀ + a₀₁ p₁ + t₀, a₁₀ p₀ + a₁₁ p₁ + t₁)`. -/
noncomputable def pullbackPoly (a₀₀ a₀₁ t₀ a₁₀ a₁₁ t₁ : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval
    (![MvPolynomial.C a₀₀ * MvPolynomial.X 0 + MvPolynomial.C a₀₁ * MvPolynomial.X 1 + MvPolynomial.C t₀,
       MvPolynomial.C a₁₀ * MvPolynomial.X 0 + MvPolynomial.C a₁₁ * MvPolynomial.X 1 + MvPolynomial.C t₁] :
      Fin 2 → MvPolynomial (Fin 2) ℝ) f

lemma eval_pullbackPoly (a₀₀ a₀₁ t₀ a₁₀ a₁₁ t₁ : ℝ) (f : MvPolynomial (Fin 2) ℝ) (p : ℝ²) :
    MvPolynomial.eval (fun i => p i) (pullbackPoly a₀₀ a₀₁ t₀ a₁₀ a₁₁ t₁ f) =
      MvPolynomial.eval ![a₀₀ * p 0 + a₀₁ * p 1 + t₀, a₁₀ * p 0 + a₁₁ * p 1 + t₁] f := by
  unfold pullbackPoly
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | mul_X f₁ i ih =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih]
    congr 1
    fin_cases i <;> simp

lemma totalDegree_pullbackPoly_le (a₀₀ a₀₁ t₀ a₁₀ a₁₁ t₁ : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    (pullbackPoly a₀₀ a₀₁ t₀ a₁₀ a₁₁ t₁ f).totalDegree ≤ f.totalDegree := by
  unfold pullbackPoly
  set v : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![MvPolynomial.C a₀₀ * MvPolynomial.X 0 + MvPolynomial.C a₀₁ * MvPolynomial.X 1 + MvPolynomial.C t₀,
      MvPolynomial.C a₁₀ * MvPolynomial.X 0 + MvPolynomial.C a₁₁ * MvPolynomial.X 1 + MvPolynomial.C t₁]
  have hlin : ∀ i : Fin 2, (v i).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
  have hpow : ∀ (q : MvPolynomial (Fin 2) ℝ) (k : ℕ), q.totalDegree ≤ 1 → (q ^ k).totalDegree ≤ k := by
    intro q k hq
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  conv_lhs => rw [f.as_sum, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
  have h1 : (MvPolynomial.C (f.coeff d) * ((v 0) ^ d 0 * (v 1) ^ d 1)).totalDegree ≤ d 0 + d 1 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (MvPolynomial.totalDegree_mul _ _)
      (add_le_add (hpow (v 0) (d 0) (hlin 0)) (hpow (v 1) (d 1) (hlin 1)))
  have h2 : d 0 + d 1 ≤ f.totalDegree := by
    have hle := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
    exact hle
  exact le_trans h1 h2

/-- Any polynomial of total degree `≤ 2` in `ℝ[X₀, X₁]` evaluates as a quadratic polynomial in `(x, y)`. -/
lemma eval_deg_le_two (g : MvPolynomial (Fin 2) ℝ) (hg : g.totalDegree ≤ 2) :
    ∃ a₀₀ a₁₀ a₀₁ a₂₀ a₁₁ a₀₂ : ℝ,
      (∀ x y : ℝ, MvPolynomial.eval ![x, y] g =
        a₀₀ + a₁₀ * x + a₀₁ * y + a₂₀ * x ^ 2 + a₁₁ * x * y + a₀₂ * y ^ 2) ∧
      (g = 0 ↔ a₀₀ = 0 ∧ a₁₀ = 0 ∧ a₀₁ = 0 ∧ a₂₀ = 0 ∧ a₁₁ = 0 ∧ a₀₂ = 0) := by
  let e00 : Fin 2 →₀ ℕ := 0
  let e10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let e20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let e02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  refine ⟨g.coeff e00, g.coeff e10, g.coeff e01, g.coeff e20, g.coeff e11, g.coeff e02, ?_, ?_⟩
  · intro x y
    rw [MvPolynomial.eval_eq']
    have hsub : g.support ⊆ ({e00, e10, e01, e20, e11, e02} : Finset (Fin 2 →₀ ℕ)) := by
      intro d hd
      have hsum : d 0 + d 1 ≤ 2 := by
        have hle := MvPolynomial.le_totalDegree hd
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
        exact le_trans hle hg
      have hcases : d = e00 ∨ d = e10 ∨ d = e01 ∨ d = e20 ∨ d = e11 ∨ d = e02 := by
        have h0 : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by omega
        have h1 : d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 := by omega
        rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1
        · left; ext i; fin_cases i <;> simp [e00, h0, h1]
        · right; right; left; ext i; fin_cases i <;> simp [e01, h0, h1]
        · right; right; right; right; right; ext i; fin_cases i <;> simp [e02, h0, h1]
        · right; left; ext i; fin_cases i <;> simp [e10, h0, h1]
        · right; right; right; right; left; ext i; fin_cases i <;> simp [e11, h0, h1]
        · omega
        · right; right; right; left; ext i; fin_cases i <;> simp [e20, h0, h1]
        · omega
        · omega
      simpa using hcases
    rw [Finset.sum_subset hsub (fun d _ hd => by simp [MvPolynomial.notMem_support_iff.mp hd])]
    have hne : ({e00, e10, e01, e20, e11, e02} : Finset (Fin 2 →₀ ℕ)).sum
        (fun d => g.coeff d * ∏ i : Fin 2, (![x, y] : Fin 2 → ℝ) i ^ d i) =
        g.coeff e00 + g.coeff e10 * x + g.coeff e01 * y + g.coeff e20 * x ^ 2 +
          g.coeff e11 * x * y + g.coeff e02 * y ^ 2 := by
      have h00_ne : e00 ≠ e10 ∧ e00 ≠ e01 ∧ e00 ≠ e20 ∧ e00 ≠ e11 ∧ e00 ≠ e02 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have h0 := Finsupp.ext_iff.mp h 0 <;>
          have h1 := Finsupp.ext_iff.mp h 1 <;> simp [e00, e10, e01, e20, e11, e02] at h0 h1
      have h10_ne : e10 ≠ e01 ∧ e10 ≠ e20 ∧ e10 ≠ e11 ∧ e10 ≠ e02 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have h0 := Finsupp.ext_iff.mp h 0 <;>
          have h1 := Finsupp.ext_iff.mp h 1 <;> simp [e10, e01, e20, e11, e02] at h0 h1
      have h01_ne : e01 ≠ e20 ∧ e01 ≠ e11 ∧ e01 ≠ e02 := by
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have h0 := Finsupp.ext_iff.mp h 0 <;>
          have h1 := Finsupp.ext_iff.mp h 1 <;> simp [e01, e20, e11, e02] at h0 h1
      have h20_ne : e20 ≠ e11 ∧ e20 ≠ e02 := by
        refine ⟨?_, ?_⟩ <;> intro h <;> have h0 := Finsupp.ext_iff.mp h 0 <;>
          have h1 := Finsupp.ext_iff.mp h 1 <;> simp [e20, e11, e02] at h0 h1
      have h11_ne : e11 ≠ e02 := by
        intro h; have h0 := Finsupp.ext_iff.mp h 0; simp [e11, e02] at h0
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        h00_ne, h10_ne, h01_ne, h20_ne, h11_ne, or_self, not_false_eq_true, Fin.prod_univ_two,
        e00, e10, e01, e20, e11, e02, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply,
        Finsupp.coe_add, Pi.add_apply]
      norm_num; ring
    exact hne
  · constructor
    · intro h; subst h; simp
    · rintro ⟨h00, h10, h01, h20, h11, h02⟩
      ext d
      change g.coeff d = 0
      by_cases hd : d ∈ g.support
      · have hsum : d 0 + d 1 ≤ 2 := by
          have hle := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
          exact le_trans hle hg
        have h0 : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by omega
        have h1 : d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 := by omega
        rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1
        · have : d = e00 := by ext i; fin_cases i <;> simp [e00, h0, h1]
          rw [this, h00]
        · have : d = e01 := by ext i; fin_cases i <;> simp [e01, h0, h1]
          rw [this, h01]
        · have : d = e02 := by ext i; fin_cases i <;> simp [e02, h0, h1]
          rw [this, h02]
        · have : d = e10 := by ext i; fin_cases i <;> simp [e10, h0, h1]
          rw [this, h10]
        · have : d = e11 := by ext i; fin_cases i <;> simp [e11, h0, h1]
          rw [this, h11]
        · omega
        · have : d = e20 := by ext i; fin_cases i <;> simp [e20, h0, h1]
          rw [this, h20]
        · omega
        · omega
      · exact MvPolynomial.notMem_support_iff.mp hd

/-- A degree `≤ 2` zero set containing a line is a union of at most two lines, so holds `≤ 4`
points of any `NonTrilinear` set. -/
lemma card_on_conic_of_containsLine {X : Finset ℝ²} (hNT : NonTrilinear (X : Set ℝ²))
    {f : MvPolynomial (Fin 2) ℝ} (hf0 : f ≠ 0) (hfdeg : f.totalDegree ≤ 2)
    (hline : containsLine (polyZeroSet f)) :
    (by classical exact (X.filter fun p => p ∈ polyZeroSet f).card) ≤ 4 := by
  classical
  obtain ⟨L, hLdim, hLsub⟩ := hline
  have hLne : (L : Set ℝ²).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : L = ⊥ := SetLike.coe_injective (by simp [hemp])
    rw [this, AffineSubspace.direction_bot, finrank_bot] at hLdim
    omega
  obtain ⟨p₀, hp₀⟩ := hLne
  have hdir_ne : (L.direction : Submodule ℝ ℝ²) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hLdim; omega
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
  let u : ℝ² := (‖v‖⁻¹) • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have huL : u ∈ L.direction := Submodule.smul_mem _ _ hvL
  let uperp : ℝ² := c2e (Complex.I * e2c u)
  -- Orthogonal similarity mapping x-axis to L: `(x, y) ↦ p₀ + x • u + y • uperp`
  let s : Similarity :=
    { scale := 1
      hscale := zero_lt_one
      rot := e2c u
      hrot := by rw [norm_e2c, hu_norm]
      trans := e2c p₀ }
  have hs_formula : ∀ p : ℝ², s.apply p = p₀ + (p 0) • u + (p 1) • uperp := by
    intro p
    apply e2c_injective
    simp only [s, Similarity.apply, uperp, e2c_c2e, e2c_add, e2c_smul, Complex.ofReal_one, one_mul]
    have hp : e2c p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [e2c]
    rw [hp]; ring
  let g := pullbackPoly (u 0) (-u 1) (p₀ 0) (u 1) (u 0) (p₀ 1) f
  have hg_eval : ∀ p : ℝ², MvPolynomial.eval (fun i => p i) g =
      MvPolynomial.eval (fun i => (s.apply p) i) f := by
    intro p
    rw [eval_pullbackPoly]
    apply congrArg (fun v => MvPolynomial.eval v f)
    ext i
    rw [hs_formula]
    fin_cases i <;> simp [uperp, e2c, c2e] <;> ring
  have hg_deg : g.totalDegree ≤ 2 := le_trans (totalDegree_pullbackPoly_le _ _ _ _ _ _ f) hfdeg
  obtain ⟨a₀₀, a₁₀, a₀₁, a₂₀, a₁₁, a₀₂, hgeval, hgzero⟩ := eval_deg_le_two g hg_deg
  have hgx0 : ∀ x : ℝ, a₀₀ + a₁₀ * x + a₂₀ * x ^ 2 = 0 := by
    intro x
    let q : ℝ² := WithLp.toLp 2 ![x, 0]
    have hqL : s.apply q ∈ L := by
      rw [hs_formula]
      have : (q 0) • u + (q 1) • uperp = x • u := by simp [q]
      rw [add_assoc, this]
      have hmem : x • u ∈ L.direction := Submodule.smul_mem _ x huL
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hmem hp₀
    have hfz : MvPolynomial.eval (fun i => (s.apply q) i) f = 0 := hLsub hqL
    have hgz := (hg_eval q).trans hfz
    have hvec : (fun i => q i) = ![x, 0] := by ext i; fin_cases i <;> simp [q]
    rw [hvec, hgeval] at hgz
    linarith
  have ha00 : a₀₀ = 0 := by simpa using hgx0 0
  have ha10 : a₁₀ = 0 := by
    have h1 := hgx0 1; have hm1 := hgx0 (-1); linarith
  have ha20 : a₂₀ = 0 := by
    have h1 := hgx0 1; linarith
  -- Now g(x, y) = y * (a₀₁ + a₁₁ x + a₀₂ y)
  -- Since f ≠ 0, g ≠ 0 (because s.apply is surjective and ℝ[x,y] is infinite-field)
  have hg_ne0 : g ≠ 0 := by
    intro hg0
    apply hf0
    obtain ⟨b₀₀, b₁₀, b₀₁, b₂₀, b₁₁, b₀₂, hfeval, hfzero⟩ := eval_deg_le_two f hfdeg
    have hall : ∀ x y : ℝ, MvPolynomial.eval ![x, y] f = 0 := by
      intro x y
      let p : ℝ² := WithLp.toLp 2 ![x, y]
      have h1 := hg_eval (s.inv.apply p)
      rw [s.apply_inv_right, hg0, map_zero] at h1
      have hvec : (fun i => p i) = ![x, y] := by ext i; fin_cases i <;> simp [p]
      rw [hvec] at h1
      exact h1.symm
    have h00 := hall 0 0; rw [hfeval] at h00
    have h10 := hall 1 0; rw [hfeval] at h10
    have hm10 := hall (-1) 0; rw [hfeval] at hm10
    have h01 := hall 0 1; rw [hfeval] at h01
    have h0m1 := hall 0 (-1); rw [hfeval] at h0m1
    have h11 := hall 1 1; rw [hfeval] at h11
    exact hfzero.mpr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hnotall : ¬ (a₀₁ = 0 ∧ a₁₁ = 0 ∧ a₀₂ = 0) := by
    rintro ⟨h1, h2, h3⟩
    exact hg_ne0 (hgzero.mpr ⟨ha00, ha10, h1, ha20, h2, h3⟩)
  -- Every point p ∈ polyZeroSet f has q = s.inv.apply p with q 1 = 0 (so p ∈ L) OR a₀₁ + a₁₁ (q 0) + a₀₂ (q 1) = 0
  by_cases hlin0 : a₁₁ = 0 ∧ a₀₂ = 0
  · -- Then a₀₁ ≠ 0, so g(x,y) = a₀₁ * y, hence polyZeroSet f ⊆ L
    have ha01_ne : a₀₁ ≠ 0 := fun h => hnotall ⟨h, hlin0.1, hlin0.2⟩
    have hsubL : X.filter (fun p => p ∈ polyZeroSet f) ⊆ X.filter (fun p => p ∈ L) := by
      intro p hp
      obtain ⟨hpX, hpf⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨hpX, ?_⟩
      let q := s.inv.apply p
      have hgz : MvPolynomial.eval (fun i => q i) g = 0 := by
        rw [hg_eval, s.apply_inv_right]; exact hpf
      have hvec : (fun i => q i) = ![q 0, q 1] := by ext i; fin_cases i <;> rfl
      rw [hvec, hgeval, ha00, ha10, ha20, hlin0.1, hlin0.2] at hgz
      have hq1 : q 1 = 0 := by
        have : a₀₁ * q 1 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left ha01_ne
      have hp_eq : p = p₀ + (q 0) • u := by
        have := hs_formula q
        rw [s.apply_inv_right, hq1, zero_smul, add_zero] at this
        exact this
      rw [hp_eq]
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ (q 0) huL) hp₀
    exact le_trans (Finset.card_le_card hsubL) (le_trans (card_on_line_le_two hNT L hLdim) (by norm_num))
  · -- Define the second line directly in p-space via the orthogonal inverse coordinates of s
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    let ψ : ℝ² →ₗ[ℝ] ℝ :=
      { toFun := fun v => a₁₁ * (u 0 * v 0 + u 1 * v 1) + a₀₂ * (-u 1 * v 0 + u 0 * v 1)
        map_add' := fun v₁ v₂ => by simp; ring
        map_smul' := fun r v => by simp; ring }
    have hψ_u : ψ u = a₁₁ := by
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination a₁₁ * hu_sq
    have hψ_uperp : ψ uperp = a₀₂ := by
      simp [ψ, uperp, e2c, c2e]
      linear_combination a₀₂ * hu_sq
    have hex_nz : ∃ v₁ : ℝ², ψ v₁ ≠ 0 := by
      by_cases h1 : a₁₁ ≠ 0
      · exact ⟨u, by rw [hψ_u]; exact h1⟩
      · push Not at h1
        have h2 : a₀₂ ≠ 0 := fun h2 => hlin0 ⟨h1, h2⟩
        exact ⟨uperp, by rw [hψ_uperp]; exact h2⟩
    obtain ⟨v₁, hv₁⟩ := hex_nz
    have hsurj : Function.Surjective ψ := fun r =>
      ⟨(r * (ψ v₁)⁻¹) • v₁, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₁, mul_one]⟩
    have hrange_top : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hker_dim : Module.finrank ℝ (LinearMap.ker ψ) = 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker ψ
      rw [hrange_top, finrank_top] at hrk
      have h2 : Module.finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin
      have h1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
      omega
    obtain ⟨p₁, hp₁⟩ := hsurj (ψ p₀ - a₀₁)
    let L₂ : AffineSubspace ℝ ℝ² := AffineSubspace.mk' p₁ (LinearMap.ker ψ)
    have hL₂dim : Module.finrank ℝ L₂.direction = 1 := by
      rw [AffineSubspace.direction_mk', hker_dim]
    have hsub : X.filter (fun p => p ∈ polyZeroSet f) ⊆
        (X.filter fun p => p ∈ L) ∪ (X.filter fun p => p ∈ L₂) := by
      intro p hp
      obtain ⟨hpX, hpf⟩ := Finset.mem_filter.mp hp
      let q := s.inv.apply p
      have hgz : MvPolynomial.eval (fun i => q i) g = 0 := by
        rw [hg_eval, s.apply_inv_right]; exact hpf
      have hvec : (fun i => q i) = ![q 0, q 1] := by ext i; fin_cases i <;> rfl
      rw [hvec, hgeval, ha00, ha10, ha20] at hgz
      have hprod : q 1 * (a₀₁ + a₁₁ * q 0 + a₀₂ * q 1) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with hq1 | hlin
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hpX, ?_⟩
        have hp_eq : p = p₀ + (q 0) • u := by
          have := hs_formula q
          rw [s.apply_inv_right, hq1, zero_smul, add_zero] at this
          exact this
        rw [hp_eq]
        simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ (q 0) huL) hp₀
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hpX, ?_⟩
        change p ∈ AffineSubspace.mk' p₁ (LinearMap.ker ψ)
        rw [AffineSubspace.mem_mk']
        show ψ (p -ᵥ p₁) = 0
        have hp_eq : p = p₀ + (q 0) • u + (q 1) • uperp := by
          have := hs_formula q; rw [s.apply_inv_right] at this; exact this
        have hsmul1 : ψ ((q 0) • u) = q 0 * a₁₁ := by rw [map_smul, hψ_u, smul_eq_mul]
        have hsmul2 : ψ ((q 1) • uperp) = q 1 * a₀₂ := by rw [map_smul, hψ_uperp, smul_eq_mul]
        rw [vsub_eq_sub, map_sub, hp₁, hp_eq, map_add, map_add, hsmul1, hsmul2]
        linarith
    calc (X.filter fun p => p ∈ polyZeroSet f).card
        ≤ ((X.filter fun p => p ∈ L) ∪ (X.filter fun p => p ∈ L₂)).card := Finset.card_le_card hsub
      _ ≤ (X.filter fun p => p ∈ L).card + (X.filter fun p => p ∈ L₂).card := Finset.card_union_le _ _
      _ ≤ 2 + 2 := add_le_add (card_on_line_le_two hNT L hLdim) (card_on_line_le_two hNT L₂ hL₂dim)
      _ = 4 := by norm_num

/-- A degree `≤ 2` zero set containing a circle equals that circle, so holds `≤ 3`
points of any `NoFourConcyclic` set. -/
lemma card_on_conic_of_containsCircle {X : Finset ℝ²} (hNC : NoFourConcyclic (X : Set ℝ²))
    {f : MvPolynomial (Fin 2) ℝ} (hf0 : f ≠ 0) (hfdeg : f.totalDegree ≤ 2)
    (hcirc : containsCircle (polyZeroSet f)) :
    (by classical exact (X.filter fun p => p ∈ polyZeroSet f).card) ≤ 3 := by
  classical
  obtain ⟨c, r, hr, hsubC⟩ := hcirc
  let s : Similarity :=
    { scale := r
      hscale := hr
      rot := 1
      hrot := by simp
      trans := e2c c }
  have hs_formula : ∀ p : ℝ², s.apply p = c + r • p := by
    intro p; apply e2c_injective
    simp [s, Similarity.apply, e2c_add, e2c_smul]; ring
  let g := pullbackPoly r 0 (c 0) 0 r (c 1) f
  have hg_eval : ∀ p : ℝ², MvPolynomial.eval (fun i => p i) g =
      MvPolynomial.eval (fun i => (s.apply p) i) f := by
    intro p
    rw [eval_pullbackPoly]
    apply congrArg (fun v => MvPolynomial.eval v f)
    ext i; rw [hs_formula]; fin_cases i <;> simp <;> ring
  have hg_deg : g.totalDegree ≤ 2 := le_trans (totalDegree_pullbackPoly_le _ _ _ _ _ _ f) hfdeg
  obtain ⟨a₀₀, a₁₀, a₀₁, a₂₀, a₁₁, a₀₂, hgeval, hgzero⟩ := eval_deg_le_two g hg_deg
  have honC : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      a₀₀ + a₁₀ * x + a₀₁ * y + a₂₀ * x ^ 2 + a₁₁ * x * y + a₀₂ * y ^ 2 = 0 := by
    intro x y hxy
    let q : ℝ² := WithLp.toLp 2 ![x, y]
    have hq1 : dist (s.apply q) c = r := by
      rw [hs_formula, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hr)]
      have hqn : ‖q‖ = 1 := by
        have hsq : ‖q‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [q, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hxy]
        nlinarith [norm_nonneg q]
      rw [hqn, mul_one]
    have hfz : MvPolynomial.eval (fun i => (s.apply q) i) f = 0 := hsubC hq1
    have hgz := (hg_eval q).trans hfz
    have hvec : (fun i => q i) = ![x, y] := by ext i; fin_cases i <;> simp [q]
    rw [hvec, hgeval] at hgz
    exact hgz
  have h1 := honC 1 0 (by norm_num)
  have h2 := honC (-1) 0 (by norm_num)
  have h3 := honC 0 1 (by norm_num)
  have h4 := honC 0 (-1) (by norm_num)
  have h5 := honC (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) (by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith)
  have ha10 : a₁₀ = 0 := by linarith
  have ha01 : a₀₁ = 0 := by linarith
  have ha20 : a₂₀ = -a₀₀ := by linarith
  have ha02 : a₀₂ = -a₀₀ := by linarith
  have ha11 : a₁₁ = 0 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hmul : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by nlinarith
    have h5' : a₀₀ + a₁₀ * (Real.sqrt 2 / 2) + a₀₁ * (Real.sqrt 2 / 2) +
        a₂₀ * (Real.sqrt 2 / 2) ^ 2 + a₁₁ * ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) +
        a₀₂ * (Real.sqrt 2 / 2) ^ 2 = 0 := by
      rw [← mul_assoc]; exact h5
    rw [ha10, ha01, ha20, ha02, hmul, hsq] at h5'
    linarith
  have ha00_ne : a₀₀ ≠ 0 := by
    intro h0
    apply hf0
    have hg0 : g = 0 := hgzero.mpr ⟨h0, ha10, ha01, by linarith, ha11, by linarith⟩
    obtain ⟨b₀₀, b₁₀, b₀₁, b₂₀, b₁₁, b₀₂, hfeval, hfzero⟩ := eval_deg_le_two f hfdeg
    have hall : ∀ x y : ℝ, MvPolynomial.eval ![x, y] f = 0 := by
      intro x y
      let p : ℝ² := WithLp.toLp 2 ![x, y]
      have h1' := hg_eval (s.inv.apply p)
      rw [s.apply_inv_right, hg0, map_zero] at h1'
      have hvec : (fun i => p i) = ![x, y] := by ext i; fin_cases i <;> simp [p]
      rw [hvec] at h1'; exact h1'.symm
    have k00 := hall 0 0; rw [hfeval] at k00
    have k10 := hall 1 0; rw [hfeval] at k10
    have km10 := hall (-1) 0; rw [hfeval] at km10
    have k01 := hall 0 1; rw [hfeval] at k01
    have k0m1 := hall 0 (-1); rw [hfeval] at k0m1
    have k11 := hall 1 1; rw [hfeval] at k11
    exact hfzero.mpr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hsub : X.filter (fun p => p ∈ polyZeroSet f) ⊆ X.filter (fun p => dist p c = r) := by
    intro p hp
    obtain ⟨hpX, hpf⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpX, ?_⟩
    let q := s.inv.apply p
    have hgz : MvPolynomial.eval (fun i => q i) g = 0 := by
      rw [hg_eval, s.apply_inv_right]; exact hpf
    have hvec : (fun i => q i) = ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hvec, hgeval, ha10, ha01, ha11, ha20, ha02] at hgz
    have hqsq : q 0 ^ 2 + q 1 ^ 2 = 1 := by
      have : a₀₀ * (1 - (q 0 ^ 2 + q 1 ^ 2)) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left ha00_ne
      linarith
    have hqn : ‖q‖ = 1 := by
      have hsq : ‖q‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hqsq]
      nlinarith [norm_nonneg q]
    have hp_eq : p = c + r • q := by
      have := hs_formula q; rw [s.apply_inv_right] at this; exact this
    rw [hp_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hr), hqn, mul_one]
  exact le_trans (Finset.card_le_card hsub) (card_on_circle_le_three hNC c r)

/-- Lemma 3.4 (few points on conics): under `HypPdZ`, `(G)`, and `D ≤ n`,
`M₂(X) ≤ max(4, (n / c₂)^(3/4))`. -/
lemma lem_conic (hPdZ : HypPdZ2w) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) → distinctDistances X ≤ X.card →
        (maxOnConic X : ℝ) ≤ max 4 (((X.card : ℝ) / c₂) ^ ((5 : ℝ) / 6)) := by
  classical
  obtain ⟨c₂, hc₂, hpdz2⟩ := hPdZ
  refine ⟨c₂, hc₂, fun X hG hDn => ?_⟩
  unfold maxOnConic
  set S : Set ℕ := {m : ℕ | ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ 2 ∧
    (X.filter fun p => p ∈ polyZeroSet f).card = m}
  have hS_ne : S.Nonempty := ⟨0, MvPolynomial.C 1, by simp, by simp, by
    simp [polyZeroSet]⟩
  have hS_bdd : BddAbove S := ⟨X.card, by rintro m ⟨f, _, _, rfl⟩; exact Finset.card_filter_le _ _⟩
  -- Since S is a nonempty bounded set of ℕ, sSup S ∈ S
  have hmem : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨f, hf0, hfdeg, hfcard⟩ := hmem
  rw [← hfcard]
  by_cases hL : containsLine (polyZeroSet f)
  · have hle := card_on_conic_of_containsLine hG.1 hf0 hfdeg hL
    exact le_trans (by exact_mod_cast hle) (le_max_left _ _)
  by_cases hC : containsCircle (polyZeroSet f)
  · have hle := card_on_conic_of_containsCircle hG.2 hf0 hfdeg hC
    exact le_trans (by exact_mod_cast le_trans hle (by norm_num : 3 ≤ 4)) (le_max_left _ _)
  set P := X.filter fun p => p ∈ polyZeroSet f
  by_cases hP4 : P.card ≤ 4
  · exact le_trans (by exact_mod_cast hP4) (le_max_left _ _)
  push Not at hP4
  have hP2 : 2 ≤ P.card := by omega
  have hPsub : (P : Set ℝ²) ⊆ polyZeroSet f := fun p hp => (Finset.mem_filter.mp hp).2
  have hdist_P := hpdz2 f hf0 hfdeg hL hC P hP2 hPsub
  have hD_mono : distinctDistances P ≤ distinctDistances X := by
    unfold distinctDistances distanceSet
    apply Finset.card_le_card
    apply Finset.image_subset_image
    intro ab hab
    rw [Finset.mem_offDiag] at hab ⊢
    exact ⟨(Finset.mem_filter.mp hab.1).1, (Finset.mem_filter.mp hab.2.1).1, hab.2.2⟩
  have hD_le : (distinctDistances P : ℝ) ≤ (X.card : ℝ) := by
    exact_mod_cast le_trans hD_mono hDn
  have hpow : (P.card : ℝ) ^ ((6 : ℝ) / 5) ≤ (X.card : ℝ) / c₂ := by
    rw [le_div_iff₀ hc₂]; linarith
  have hP_le : (P.card : ℝ) ≤ ((X.card : ℝ) / c₂) ^ ((5 : ℝ) / 6) := by
    have hnn : 0 ≤ (P.card : ℝ) := Nat.cast_nonneg _
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpow (by norm_num : (0 : ℝ) ≤ 5 / 6)
    rw [← Real.rpow_mul hnn] at h1
    norm_num at h1
    exact h1
  exact le_trans hP_le (le_max_right _ _)

end Erdos655
