module

public import Mathlib

@[expose] public section

/-!
# CPS L6 helper: acceleration parallel to velocity gives a line

`line_of_accel_parallel`: a curve `γ` on `[a, b]` with `γ'' = α • γ'` and `α` continuous stays on
the line through `γ a` with direction `γ' a`. Proof: every linear functional `φ` with
`φ (γ' a) = 0` gives a scalar solution `φ ∘ γ'` of `y' = α y` with `y a = 0`; Gronwall uniqueness
(`ODE_solution_unique_of_mem_Icc_right`) gives `φ ∘ γ' = 0`, so `φ ∘ γ` is constant. A vector
killed by every such functional lies in `span {γ' a}`.

`line_of_accel_parallelK` is the version over `RCLike 𝕜`: real time `t`, `𝕜`-valued `α`, a
`𝕜`-space `E` and `𝕜`-linear functionals; the curve stays on the `𝕜`-line. Gronwall uniqueness
holds in `𝕜` as a real normed space.
-/

open Set

namespace Erdos655.CPS

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Scalar linear ODE uniqueness: `y' = α y` on `[a, b]` with `α` continuous and `y a = 0`
forces `y = 0` on `[a, b]`. -/
lemma eq_zero_of_hasDerivAt_mul_self {y α : ℝ → 𝕜} {a b : ℝ}
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (α t * y t) t) (hα : ContinuousOn α (Icc a b))
    (ha : y a = 0) : ∀ t ∈ Icc a b, y t = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  set K : NNReal := ⟨max C 0, le_max_right _ _⟩ with hK
  have hlip : ∀ t ∈ Ico a b, LipschitzOnWith K (fun x : 𝕜 => α t * x) univ := by
    intro t ht
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x x' => ?_)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
    have h1 : ‖α t‖ ≤ max C 0 := le_trans (hC t (Ico_subset_Icc_self ht)) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hcont : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have key : EqOn y (fun _ => (0 : 𝕜)) (Icc a b) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun t x => α t * x) (s := fun _ => univ) hlip
      hcont (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const
      (fun t _ => by simpa using hasDerivWithinAt_const t (Ici t) (0 : 𝕜))
      (fun _ _ => mem_univ _) ha
  intro t ht
  exact key ht

/-- **CPS L6 helper over `RCLike 𝕜`.** A `C¹` curve (real time) in a `𝕜`-space whose
acceleration is a continuous `𝕜`-multiple of its velocity stays on the `𝕜`-line through `γ a` with
direction `γ' a`. -/
theorem line_of_accel_parallelK {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [FiniteDimensional 𝕜 E] {γ γ' : ℝ → E}
    {α : ℝ → 𝕜} {a b : ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t ∈ Icc a b, HasDerivAt γ' (α t • γ' t) t) (hα : ContinuousOn α (Icc a b)) :
    ∀ t ∈ Icc a b, ∃ s : 𝕜, γ a + s • γ' a = γ t := by
  intro t ht
  have hφ : ∀ φ : E →ₗ[𝕜] 𝕜, φ (γ' a) = 0 → φ (γ t - γ a) = 0 := by
    intro φ hφa
    set φc : E →L[ℝ] 𝕜 := (LinearMap.toContinuousLinearMap φ).restrictScalars ℝ with hφc
    have hφc_apply : ∀ x, φc x = φ x := fun x => rfl
    have h1 : ∀ u ∈ Icc a b, φ (γ' u) = 0 := by
      refine eq_zero_of_hasDerivAt_mul_self (y := fun u => φ (γ' u)) (α := α) ?_ hα hφa
      intro u hu
      have hd := (φc.hasFDerivAt).comp_hasDerivAt u (hγ' u hu)
      simp only [Function.comp_def, hφc_apply, map_smul, smul_eq_mul] at hd
      exact hd
    have h2 : ∀ u ∈ Icc a b, φ (γ u) = φ (γ a) := by
      have hcont : ContinuousOn (fun u => φ (γ u)) (Icc a b) := fun u hu =>
        ((φc.hasFDerivAt).comp_hasDerivAt u (hγ u hu)).continuousAt.continuousWithinAt
      refine constant_of_has_deriv_right_zero hcont ?_
      intro u hu
      have hd := (φc.hasFDerivAt).comp_hasDerivAt u (hγ u (Ico_subset_Icc_self hu))
      simp only [Function.comp_def, hφc_apply, h1 u (Ico_subset_Icc_self hu)] at hd
      exact hd.hasDerivWithinAt
    rw [map_sub, h2 t ht, sub_self]
  by_contra hne
  have hnot : γ t - γ a ∉ Submodule.span 𝕜 {γ' a} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨s, hs⟩
    exact hne ⟨s, by rw [hs]; abel⟩
  obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  apply hf
  apply hφ f
  have hmem : f (γ' a) ∈ (Submodule.span 𝕜 {γ' a}).map f :=
    Submodule.mem_map_of_mem (Submodule.subset_span rfl)
  rw [hker] at hmem
  simpa using hmem

/-- **CPS L6 helper.** A `C¹` curve whose acceleration is a continuous multiple of its velocity
stays on the line through `γ a` with direction `γ' a`. The conclusion `∃ s, γ a + s • γ' a = γ t`
is `γ t ∈ line (γ a) (γ' a)` for `line a v = Set.range fun s => a + s • v`. -/
theorem line_of_accel_parallel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {γ γ' : ℝ → E} {α : ℝ → ℝ} {a b : ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t ∈ Icc a b, HasDerivAt γ' (α t • γ' t) t) (hα : ContinuousOn α (Icc a b)) :
    ∀ t ∈ Icc a b, ∃ s : ℝ, γ a + s • γ' a = γ t :=
  line_of_accel_parallelK hγ hγ' hα

end Erdos655.CPS
