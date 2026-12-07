module

public import Erdos655.CPS.Ruled
public import Erdos655.CPS.Divide
public import Erdos655.CPS.Regulus
public import Erdos655.CPS.RegulusPoly

@[expose] public section

/-!
# CPS L7: a doubly ruled piece is a plane or a regulus

Route of CPS-REFEREE §2 with the cheaper chart, over `RCLike 𝕜`. (i) Near a point with
`∂₀P ≠ 0`, the projection `x ↦ (x₁, x₂)` is injective on `Z P` (the chart `(P, x₁, x₂)` is a local
homeomorphism, inverse function theorem). (ii) Projected lines meet by
Cramer's rule; the two lifts coincide by (i). Hence the `V₂`-line through every `p ∈ Z P` near
`z₀` meets three fixed `V₁`-lines `m₀, m₁, m₂` (through points of the `V₂`-line of `z₀`) at three
distinct parameters. (iii) If two `mᵢ` are coplanar, every such `V₂`-line, hence `Z P` near `z₀`,
lies in that plane, and L4 gives `deg P ≤ 1`. Otherwise the `mᵢ` are pairwise skew; L8 gives a
regulus `R = Z q` (`deg q ≤ 2`) containing them, every such `V₂`-line has three zeros of `q`, so
L4 gives `P ∣ q`; at `deg P = 2`, `Z P = Z q = R`.
-/

open MvPolynomial Set Filter Topology Metric

namespace Erdos655.CPS

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Graph injectivity -/

/-- Near a point with `∂₀P ≠ 0`, points of `Z P` are determined by their last two coordinates:
the chart `x ↦ (P x, x₁, x₂)` is injective near `z₀` (inverse function theorem). -/
lemma graph_inj {P : MvPolynomial (Fin 3) 𝕜} {z₀ : Fin 3 → 𝕜} (hx : eval z₀ (pderiv 0 P) ≠ 0) :
    ∃ ρ > 0, ∀ p ∈ zeroSet P ∩ ball z₀ ρ, ∀ q ∈ zeroSet P ∩ ball z₀ ρ,
      p 1 = q 1 → p 2 = q 2 → p = q := by
  obtain ⟨e, he⟩ := exists_chart (P := P) hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    ((he.toOpenPartialHomeomorph (chartF P)).open_source.mem_nhds
      he.mem_toOpenPartialHomeomorph_source)
  refine ⟨ρ, hρ, fun p hp q hq h1 h2 =>
    (he.toOpenPartialHomeomorph (chartF P)).injOn (hball hp.2) (hball hq.2) ?_⟩
  rw [he.toOpenPartialHomeomorph_coe]
  have hp0 : eval p P = 0 := hp.1
  have hq0 : eval q P = 0 := hq.1
  funext i
  fin_cases i
  · show eval p P = eval q P
    rw [hp0, hq0]
  · exact h1
  · exact h2

/-! ### Meeting a fixed line -/

/-- The `V`-line through every `p ∈ Z P` near `z₀` meets the line `b + t w ⊆ Z P`, at a parameter
`r p` continuous at `z₀` with `r z₀ = u` (where `b = z₀ + u V(z₀)`). -/
lemma grid_meet {P : MvPolynomial (Fin 3) 𝕜} {z₀ : Fin 3 → 𝕜} {ρ : ℝ}
    (hinj : ∀ p ∈ zeroSet P ∩ ball z₀ ρ, ∀ q ∈ zeroSet P ∩ ball z₀ ρ,
      p 1 = q 1 → p 2 = q 2 → p = q)
    {V : (Fin 3 → 𝕜) → (Fin 3 → 𝕜)} (hVc : ContinuousAt V z₀)
    (hVline : ∀ᶠ p in 𝓝 z₀, p ∈ zeroSet P → line p (V p) ⊆ zeroSet P)
    {b w : Fin 3 → 𝕜} (hm : line b w ⊆ zeroSet P) {u : 𝕜} (hb : b = z₀ + u • V z₀)
    (hbρ : b ∈ ball z₀ ρ) (hδ : V z₀ 1 * w 2 - V z₀ 2 * w 1 ≠ 0) :
    ∃ r : (Fin 3 → 𝕜) → 𝕜, ContinuousAt r z₀ ∧ r z₀ = u ∧
      ∀ᶠ p in 𝓝 z₀, p ∈ zeroSet P → p + r p • V p ∈ line b w := by
  obtain ⟨r, hr⟩ : ∃ r : (Fin 3 → 𝕜) → 𝕜, r = fun p =>
      (w 2 * (b 1 - p 1) - w 1 * (b 2 - p 2)) / (V p 1 * w 2 - V p 2 * w 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : (Fin 3 → 𝕜) → 𝕜, t = fun p =>
      (V p 2 * (b 1 - p 1) - V p 1 * (b 2 - p 2)) / (V p 1 * w 2 - V p 2 * w 1) := ⟨_, rfl⟩
  have hV1 : ContinuousAt (fun p => V p 1) z₀ := (continuous_apply 1).continuousAt.comp hVc
  have hV2 : ContinuousAt (fun p => V p 2) z₀ := (continuous_apply 2).continuousAt.comp hVc
  have hp1 : ContinuousAt (fun p : Fin 3 → 𝕜 => p 1) z₀ := (continuous_apply 1).continuousAt
  have hp2 : ContinuousAt (fun p : Fin 3 → 𝕜 => p 2) z₀ := (continuous_apply 2).continuousAt
  have hδc : ContinuousAt (fun p => V p 1 * w 2 - V p 2 * w 1) z₀ :=
    (hV1.mul continuousAt_const).sub (hV2.mul continuousAt_const)
  have hrc : ContinuousAt r z₀ := by
    rw [hr]
    exact ((continuousAt_const.mul (continuousAt_const.sub hp1)).sub
      (continuousAt_const.mul (continuousAt_const.sub hp2))).div hδc hδ
  have htc : ContinuousAt t z₀ := by
    rw [ht]
    exact ((hV2.mul (continuousAt_const.sub hp1)).sub
      (hV1.mul (continuousAt_const.sub hp2))).div hδc hδ
  have hb1 : b 1 - z₀ 1 = u * V z₀ 1 := by rw [hb]; simp
  have hb2 : b 2 - z₀ 2 = u * V z₀ 2 := by rw [hb]; simp
  have hr0 : r z₀ = u := by
    rw [hr]
    show (w 2 * (b 1 - z₀ 1) - w 1 * (b 2 - z₀ 2)) / (V z₀ 1 * w 2 - V z₀ 2 * w 1) = u
    rw [hb1, hb2, div_eq_iff hδ]
    ring
  have ht0 : t z₀ = 0 := by
    rw [ht]
    show (V z₀ 2 * (b 1 - z₀ 1) - V z₀ 1 * (b 2 - z₀ 2)) / (V z₀ 1 * w 2 - V z₀ 2 * w 1) = 0
    rw [hb1, hb2]
    ring
  have hq : ContinuousAt (fun p => p + r p • V p) z₀ := continuousAt_id.add (hrc.smul hVc)
  have hq' : ContinuousAt (fun p => b + t p • w) z₀ :=
    continuousAt_const.add (htc.smul continuousAt_const)
  have hq0 : z₀ + r z₀ • V z₀ = b := by rw [hr0, hb]
  have hq'0 : b + t z₀ • w = b := by rw [ht0, zero_smul, add_zero]
  have hev1 : ∀ᶠ p in 𝓝 z₀, p + r p • V p ∈ ball z₀ ρ :=
    hq.preimage_mem_nhds (isOpen_ball.mem_nhds (show z₀ + r z₀ • V z₀ ∈ ball z₀ ρ by
      rw [hq0]; exact hbρ))
  have hev2 : ∀ᶠ p in 𝓝 z₀, b + t p • w ∈ ball z₀ ρ :=
    hq'.preimage_mem_nhds (isOpen_ball.mem_nhds (show b + t z₀ • w ∈ ball z₀ ρ by
      rw [hq'0]; exact hbρ))
  have hev3 : ∀ᶠ p in 𝓝 z₀, V p 1 * w 2 - V p 2 * w 1 ≠ 0 := hδc.eventually_ne hδ
  refine ⟨r, hrc, hr0, ?_⟩
  filter_upwards [hev1, hev2, hev3, hVline] with p h1 h2 h3 h4 hp
  have key1 : r p * V p 1 - t p * w 1 = b 1 - p 1 := by
    rw [hr, ht]
    show (w 2 * (b 1 - p 1) - w 1 * (b 2 - p 2)) / (V p 1 * w 2 - V p 2 * w 1) * V p 1 -
      (V p 2 * (b 1 - p 1) - V p 1 * (b 2 - p 2)) / (V p 1 * w 2 - V p 2 * w 1) * w 1 =
        b 1 - p 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff h3]
    ring
  have key2 : r p * V p 2 - t p * w 2 = b 2 - p 2 := by
    rw [hr, ht]
    show (w 2 * (b 1 - p 1) - w 1 * (b 2 - p 2)) / (V p 1 * w 2 - V p 2 * w 1) * V p 2 -
      (V p 2 * (b 1 - p 1) - V p 1 * (b 2 - p 2)) / (V p 1 * w 2 - V p 2 * w 1) * w 2 =
        b 2 - p 2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff h3]
    ring
  have e := hinj (p + r p • V p) ⟨h4 hp ⟨r p, rfl⟩, h1⟩ (b + t p • w) ⟨hm ⟨t p, rfl⟩, h2⟩
    (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination key1)
    (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination key2)
  rw [e]
  exact ⟨t p, rfl⟩

/-! ### Planes -/

/-- The affine form `x ↦ c · (x - a)` as a polynomial. -/
noncomputable def planePoly (c a : Fin 3 → 𝕜) : MvPolynomial (Fin 3) 𝕜 :=
  ∑ i, C (c i) * (X i - C (a i))

lemma eval_planePoly (c a x : Fin 3 → 𝕜) : eval x (planePoly c a) = ∑ i, c i * (x i - a i) := by
  simp only [planePoly, map_sum, map_mul, map_sub, eval_C, eval_X]

lemma totalDegree_planePoly_le (c a : Fin 3 → 𝕜) : (planePoly c a).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_sub _ _).trans (max_le (totalDegree_X i).le (by rw [totalDegree_C]; omega))

lemma planePoly_ne_zero {c : Fin 3 → 𝕜} (hc : c ≠ 0) (a : Fin 3 → 𝕜) : planePoly c a ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  intro h0
  have := congrArg (eval (a + Pi.single j 1)) h0
  rw [eval_planePoly, map_zero] at this
  simp only [Pi.add_apply, add_sub_cancel_left] at this
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [Pi.single_eq_of_ne hij, mul_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one] at this
  exact hj this

lemma totalDegree_le_one_of_dvd_plane {P : MvPolynomial (Fin 3) 𝕜} {c a : Fin 3 → 𝕜}
    (hc : c ≠ 0) (h : P ∣ planePoly c a) : P.totalDegree ≤ 1 :=
  (totalDegree_le_of_dvd_of_isDomain h (planePoly_ne_zero hc a)).trans
    (totalDegree_planePoly_le c a)

/-- An affine form vanishing at two points of a line vanishes on its base point. -/
lemma affine_zero_of_two {c a p V : Fin 3 → 𝕜} {t₁ t₂ : 𝕜} (ht : t₁ ≠ t₂)
    (h1 : p + t₁ • V ∈ zeroSet (planePoly c a)) (h2 : p + t₂ • V ∈ zeroSet (planePoly c a)) :
    p ∈ zeroSet (planePoly c a) := by
  simp only [mem_zeroSet, eval_planePoly, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at h1 h2 ⊢
  have hK : (t₁ - t₂) * (c 0 * V 0 + c 1 * V 1 + c 2 * V 2) = 0 := by
    linear_combination h1 - h2
  have hK' := (mul_eq_zero.1 hK).resolve_left (sub_ne_zero.2 ht)
  linear_combination h1 - t₁ * hK'

lemma det_rows (v w x : Fin 3 → 𝕜) : (Matrix.of ![v, w, x]).det =
    v 0 * w 1 * x 2 - v 0 * w 2 * x 1 - v 1 * w 0 * x 2 + v 1 * w 2 * x 0 + v 2 * w 0 * x 1 -
      v 2 * w 1 * x 0 := by
  rw [Matrix.det_fin_three]
  rfl

lemma mulVec_rows (v w x c : Fin 3 → 𝕜) :
    Matrix.mulVec (Matrix.of ![v, w, x]) c =
      ![∑ i, v i * c i, ∑ i, w i * c i, ∑ i, x i * c i] := by
  funext i
  fin_cases i <;> rfl

/-- Two non-skew lines lie in a common plane. -/
lemma exists_plane_of_not_skew {a v a' v' : Fin 3 → 𝕜} (h : ¬ SkewParam a v a' v') :
    ∃ c : Fin 3 → 𝕜, c ≠ 0 ∧ line a v ⊆ zeroSet (planePoly c a) ∧
      line a' v' ⊆ zeroSet (planePoly c a) := by
  have hdet : (Matrix.of ![v, v', a' - a]).det = 0 := by
    rw [det_rows]
    unfold SkewParam at h
    by_cases h1 : ∀ s t : 𝕜, a + s • v ≠ a' + t • v'
    · have h2 : ¬ ∀ c : 𝕜, v ≠ c • v' := fun h2 => h ⟨h1, h2⟩
      push Not at h2
      obtain ⟨c, hc⟩ := h2
      rw [hc]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · push Not at h1
      obtain ⟨s, t, hst⟩ := h1
      have hd : ∀ i, (a' - a) i = s * v i - t * v' i := fun i => by
        have := congrFun hst i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [Pi.sub_apply]
        linear_combination -this
      rw [hd 0, hd 1, hd 2]
      ring
  obtain ⟨c, hc0, hc⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
  rw [mulVec_rows] at hc
  have e0 : ∑ i, v i * c i = 0 := congrFun hc 0
  have e1 : ∑ i, v' i * c i = 0 := congrFun hc 1
  have e2 : ∑ i, (a' - a) i * c i = 0 := congrFun hc 2
  simp only [Fin.sum_univ_three, Pi.sub_apply] at e0 e1 e2
  refine ⟨c, hc0, ?_, ?_⟩
  · rintro x ⟨s, rfl⟩
    show eval (a + s • v) (planePoly c a) = 0
    rw [eval_planePoly]
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination s * e0
  · rintro x ⟨s, rfl⟩
    show eval (a' + s • v') (planePoly c a) = 0
    rw [eval_planePoly]
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e2 + s * e1

/-- L4 from an eventual vanishing statement. -/
lemma dvd_of_eventually {P Q : MvPolynomial (Fin 3) 𝕜} (hP : Irreducible P) {z₀ : Fin 3 → 𝕜}
    (hz₀ : z₀ ∈ zeroSet P) (hx : eval z₀ (pderiv 0 P) ≠ 0)
    (h : ∀ᶠ p in 𝓝 z₀, p ∈ zeroSet P → eval p Q = 0) : P ∣ Q := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  exact dvd_of_vanish_near hP hz₀ hx hε fun z hz => hball (mem_ball.1 hz.2) hz.1

/-! ### L7 -/

/-- **L7 over `RCLike 𝕜`.** An irreducible `P` whose zero set is doubly ruled near a smooth
point `z₀` (L6 conclusion) has degree `≤ 1` or is a regulus. -/
theorem plane_or_regulus_of_double_rulingK {P : MvPolynomial (Fin 3) 𝕜} (hP : Irreducible P)
    {z₀ : Fin 3 → 𝕜} (hz₀ : z₀ ∈ zeroSet P) (hx : eval z₀ (pderiv 0 P) ≠ 0)
    (h : DoubleRuledAt P z₀) :
    P.totalDegree ≤ 1 ∨ ∃ R, IsRegulusK R ∧ zeroSet P = R := by
  classical
  obtain ⟨U, hU, V₁, V₂, hc₁, hc₂, hind, hlines⟩ := h
  obtain ⟨ρ, hρ, hinj⟩ := graph_inj hx
  have hz₀U : z₀ ∈ U := mem_of_mem_nhds hU
  have hV₁c : ContinuousAt V₁ z₀ := hc₁.continuousOn.continuousAt hU
  have hV₂c : ContinuousAt V₂ z₀ := hc₂.continuousOn.continuousAt hU
  have hl₀ := hlines z₀ ⟨hz₀, hz₀U⟩
  have ht₁ : D1 P z₀ (V₁ z₀) = 0 := (taylor_of_line_subset hl₀.1).1
  have ht₂ : D1 P z₀ (V₂ z₀) = 0 := (taylor_of_line_subset hl₀.2).1
  have hdet₀ : V₂ z₀ 1 * V₁ z₀ 2 - V₂ z₀ 2 * V₁ z₀ 1 ≠ 0 := by
    intro h0
    have hind0 := hind z₀ hz₀U
    have hV2ne : V₂ z₀ ≠ 0 := by simpa using hind0.ne_zero 1
    obtain ⟨c, hc⟩ := tangent_parallel hx ht₂ ht₁ hV2ne h0
    rw [LinearIndependent.pair_iff] at hind0
    have := hind0 1 (-c) (by rw [hc, one_smul, neg_smul, add_neg_cancel])
    exact one_ne_zero this.1
  have hV₂line : ∀ᶠ p in 𝓝 z₀, p ∈ zeroSet P → line p (V₂ p) ⊆ zeroSet P := by
    filter_upwards [hU] with p hp hpZ using (hlines p ⟨hpZ, hp⟩).2
  -- base points `bb u` on the `V₂`-line of `z₀`
  obtain ⟨bb, hbb⟩ : ∃ bb : 𝕜 → (Fin 3 → 𝕜), bb = fun u => z₀ + u • V₂ z₀ := ⟨_, rfl⟩
  have hbbc : Continuous bb := by
    rw [hbb]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hbb0 : bb 0 = z₀ := by rw [hbb]; simp
  have hg : ContinuousAt (fun u => V₂ z₀ 1 * V₁ (bb u) 2 - V₂ z₀ 2 * V₁ (bb u) 1) (0 : 𝕜) := by
    have hVb : ContinuousAt (fun u => V₁ (bb u)) 0 := hV₁c.comp_of_eq hbbc.continuousAt hbb0
    exact (continuousAt_const.mul ((continuous_apply 2).continuousAt.comp hVb)).sub
      (continuousAt_const.mul ((continuous_apply 1).continuousAt.comp hVb))
  have hev1 : ∀ᶠ u in 𝓝 (0 : 𝕜), bb u ∈ U :=
    hbbc.continuousAt.preimage_mem_nhds (by rw [hbb0]; exact hU)
  have hev2 : ∀ᶠ u in 𝓝 (0 : 𝕜), bb u ∈ ball z₀ ρ :=
    hbbc.continuousAt.preimage_mem_nhds (by rw [hbb0]; exact ball_mem_nhds z₀ hρ)
  have hev3 : ∀ᶠ u in 𝓝 (0 : 𝕜), V₂ z₀ 1 * V₁ (bb u) 2 - V₂ z₀ 2 * V₁ (bb u) 1 ≠ 0 :=
    hg.eventually_ne (by simpa [hbb0] using hdet₀)
  have hev : ∀ᶠ u in 𝓝 (0 : 𝕜), bb u ∈ U ∧ bb u ∈ ball z₀ ρ ∧
      V₂ z₀ 1 * V₁ (bb u) 2 - V₂ z₀ 2 * V₁ (bb u) 1 ≠ 0 :=
    hev1.and (hev2.and hev3)
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨uu, huu⟩ : ∃ uu : Fin 3 → 𝕜, uu = fun k : Fin 3 => ((((k : ℕ) : ℝ) * η / 4 : ℝ) : 𝕜) :=
    ⟨_, rfl⟩
  have huuη : ∀ k, dist (uu k) 0 < η := by
    intro k
    have hk : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
    have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul : ((k : ℕ) : ℝ) * η ≤ 2 * η := mul_le_mul_of_nonneg_right hk hη.le
    rw [huu]
    dsimp only
    rw [dist_zero_right, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    linarith
  have huu_inj : ∀ k l : Fin 3, k ≠ l → uu k ≠ uu l := by
    intro k l hkl h
    apply hkl
    simp only [huu] at h
    have h' := RCLike.ofReal_injective h
    rw [mul_div_assoc, mul_div_assoc] at h'
    have h'' := mul_right_cancel₀ (by positivity) h'
    exact Fin.ext (by exact_mod_cast h'')
  have hbU : ∀ k, bb (uu k) ∈ U := fun k => (hηball (huuη k)).1
  have hbball : ∀ k, bb (uu k) ∈ ball z₀ ρ := fun k => (hηball (huuη k)).2.1
  have hδ : ∀ k, V₂ z₀ 1 * V₁ (bb (uu k)) 2 - V₂ z₀ 2 * V₁ (bb (uu k)) 1 ≠ 0 :=
    fun k => (hηball (huuη k)).2.2
  have hbZ : ∀ k, bb (uu k) ∈ zeroSet P := fun k => hl₀.2 ⟨uu k, by rw [hbb]⟩
  have hm : ∀ k, line (bb (uu k)) (V₁ (bb (uu k))) ⊆ zeroSet P := fun k =>
    (hlines _ ⟨hbZ k, hbU k⟩).1
  have hmeet : ∀ k : Fin 3, ∃ r : (Fin 3 → 𝕜) → 𝕜, ContinuousAt r z₀ ∧ r z₀ = uu k ∧
      ∀ᶠ p in 𝓝 z₀, p ∈ zeroSet P → p + r p • V₂ p ∈ line (bb (uu k)) (V₁ (bb (uu k))) :=
    fun k => grid_meet hinj hV₂c hV₂line (hm k) (by rw [hbb]) (hbball k) (hδ k)
  choose r hrc hr0 hrmeet using hmeet
  have hdist : ∀ᶠ p in 𝓝 z₀, ∀ k l : Fin 3, k ≠ l → r k p ≠ r l p := by
    rw [Filter.eventually_all]
    intro k
    rw [Filter.eventually_all]
    intro l
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall fun _ h => absurd hkl h
    · have hne : (fun p => r k p - r l p) z₀ ≠ 0 := by
        show r k z₀ - r l z₀ ≠ 0
        rw [hr0, hr0]
        exact sub_ne_zero.2 (huu_inj k l hkl)
      filter_upwards [((hrc k).sub (hrc l)).eventually_ne hne] with p hp _
      exact sub_ne_zero.1 hp
  have hmeetall : ∀ᶠ p in 𝓝 z₀, p ∈ zeroSet P →
      ∀ k, p + r k p • V₂ p ∈ line (bb (uu k)) (V₁ (bb (uu k))) := by
    filter_upwards [Filter.eventually_all.2 hrmeet] with p hp hpZ k using hp k hpZ
  by_cases hskew : ∀ k l : Fin 3, k ≠ l →
      SkewParam (bb (uu k)) (V₁ (bb (uu k))) (bb (uu l)) (V₁ (bb (uu l)))
  · -- the three `V₁`-lines are pairwise skew: regulus
    have hw : ∀ k, V₁ (bb (uu k)) ≠ 0 := fun k => by
      simpa using (hind _ (hbU k)).ne_zero 0
    obtain ⟨R, hR, hRsub⟩ := regulus_of_three_skew_paramK (fun k => bb (uu k))
      (fun k => V₁ (bb (uu k))) hw hskew
    obtain ⟨q, hq0, hqdeg, hRq⟩ := IsRegulusK.exists_poly hR
    have hdvd : P ∣ q := by
      refine dvd_of_eventually hP hz₀ hx ?_
      filter_upwards [hmeetall, hdist] with p hp hd hpZ
      have key : ∀ k, eval (p + r k p • V₂ p) q = 0 := fun k => by
        have := hRsub k (hp hpZ k)
        rw [hRq] at this
        exact this
      have hcard : q.totalDegree < ({r 0 p, r 1 p, r 2 p} : Finset 𝕜).card := by
        rw [Finset.card_eq_three.2 ⟨_, _, _, hd 0 1 (by decide), hd 0 2 (by decide),
          hd 1 2 (by decide), rfl⟩]
        omega
      have hzero : ∀ t ∈ ({r 0 p, r 1 p, r 2 p} : Finset 𝕜), eval (p + t • V₂ p) q = 0 := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact key 0
        · exact key 1
        · exact key 2
      exact line_subset_of_card _ hcard hzero ⟨0, by simp⟩
    have hPq : P.totalDegree ≤ q.totalDegree := totalDegree_le_of_dvd_of_isDomain hdvd hq0
    by_cases hd1 : P.totalDegree ≤ 1
    · exact Or.inl hd1
    · right
      refine ⟨R, hR, ?_⟩
      obtain ⟨g, hg⟩ := hdvd
      have hP0 : P ≠ 0 := hP.ne_zero
      have hg0 : g ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hg
        exact hq0 hg
      have hdeg := totalDegree_mul_of_isDomain hP0 hg0
      rw [← hg] at hdeg
      have hgdeg : g.totalDegree = 0 := by omega
      obtain ⟨c, hgc⟩ : ∃ c, g = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 hgdeg⟩
      have hc : c ≠ 0 := by
        rintro rfl
        exact hg0 (by rw [hgc, map_zero])
      rw [hRq]
      ext y
      simp only [mem_zeroSet, hg, hgc, map_mul, eval_C, mul_eq_zero, hc, or_false]
  · -- two of the `V₁`-lines are coplanar: plane
    push Not at hskew
    obtain ⟨k, l, hkl, hns⟩ := hskew
    obtain ⟨c, hc0, hlk, hll⟩ := exists_plane_of_not_skew hns
    left
    refine totalDegree_le_one_of_dvd_plane (a := bb (uu k)) hc0 (dvd_of_eventually hP hz₀ hx ?_)
    filter_upwards [hmeetall, hdist] with p hp hd hpZ
    exact affine_zero_of_two (hd k l hkl) (hlk (hp hpZ k)) (hll (hp hpZ l))

/-- **L7.** An irreducible `P` whose zero set is doubly ruled near a smooth point `z₀` (L6
conclusion) has degree `≤ 1` or is a regulus. -/
theorem plane_or_regulus_of_double_ruling {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P)
    {z₀ : Fin 3 → ℝ} (hz₀ : z₀ ∈ zeroSet P) (hx : eval z₀ (pderiv 0 P) ≠ 0)
    (h : DoubleRuledAt P z₀) :
    P.totalDegree ≤ 1 ∨ ∃ R, IsRegulus R ∧ zeroSet P = R :=
  plane_or_regulus_of_double_rulingK hP hz₀ hx h

end Erdos655.CPS
