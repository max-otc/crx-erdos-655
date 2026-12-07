module

public import Erdos655.PTS.Basic
public import Erdos655.PTS.Width
public import Erdos655.PTS.Arcs

@[expose] public section

open Filter Finset EuclideanGeometry MeasureTheory Topology

namespace Erdos655.PTS

/-!
# Pham–Tran–Shen (arXiv:2612.00068v1) — Lemma 2.6 (Convergence to `C_{1/2}` and `σ_{1/2}`)

Proves sequential Hausdorff compactness on `B̄(0, 1)`, weak compactness via Prokhorov's theorem,
equal squared-distance distributions in the limit (via piecewise-linear ramp functions + Fubini),
identification of infinite limits as `(C_{1/2}, σ_{1/2})` via Lemma 2.5, and exclusion of finite
limits via two-scale application of Lemma 2.4.
-/

/-! ### Hausdorff convergence and sequential compactness on `B̄(0, 1)` -/

/-- Hausdorff convergence of subsets `S j ⊆ ℝ²` to `K ⊆ ℝ²`. -/
def TendstoHausdorff (S : ℕ → Set ℝ²) (K : Set ℝ²) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    (∀ p ∈ S j, ∃ q ∈ K, dist p q < η) ∧ (∀ q ∈ K, ∃ p ∈ S j, dist p q < η)

/-- `Metric.infDist` to a fixed set is `1`-Lipschitz. -/
lemma abs_infDist_sub_infDist_le (x y : ℝ²) (s : Set ℝ²) :
    |Metric.infDist x s - Metric.infDist y s| ≤ dist x y := by
  have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := s)
  have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := s)
  rw [dist_comm y x] at h2
  rw [abs_le]; constructor <;> linarith

/-- Points of a Hausdorff limit are limits of points of the approximating sets. -/
lemma exists_seq_of_tendstoHausdorff {S : ℕ → Set ℝ²} {K : Set ℝ²} (hH : TendstoHausdorff S K)
    {x : ℝ²} (hx : x ∈ K) :
    ∃ xs : ℕ → ℝ², (∀ᶠ j in atTop, xs j ∈ S j) ∧ Tendsto xs atTop (nhds x) := by
  classical
  have hev : ∀ η > 0, ∀ᶠ j in atTop, ∃ y ∈ S j, dist x y < η := fun η hη =>
    (hH η hη).mono fun j hj => by
      obtain ⟨p, hp, hd⟩ := hj.2 x hx
      exact ⟨p, hp, by rw [dist_comm]; exact hd⟩
  have hpick : ∀ j : ℕ, (S j).Nonempty →
      ∃ y ∈ S j, dist x y < Metric.infDist x (S j) + 1 / ((j : ℝ) + 1) := by
    intro j hne
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    exact (Metric.infDist_lt_iff hne).mp (by linarith)
  let xs : ℕ → ℝ² := fun j => if h : (S j).Nonempty then (hpick j h).choose else x
  have hxs : ∀ j (h : (S j).Nonempty),
      xs j ∈ S j ∧ dist x (xs j) < Metric.infDist x (S j) + 1 / ((j : ℝ) + 1) := by
    intro j h
    simp only [xs, dif_pos h]
    exact (hpick j h).choose_spec
  have hne_ev : ∀ᶠ j in atTop, (S j).Nonempty :=
    (hev 1 one_pos).mono fun j hj => by
      obtain ⟨y, hy, _⟩ := hj
      exact ⟨y, hy⟩
  refine ⟨xs, hne_ev.mono fun j h => (hxs j h).1, ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  filter_upwards [hev (ε / 2) (half_pos hε), eventually_ge_atTop N] with j hj hjN
  obtain ⟨y, hy, hyd⟩ := hj
  have hne : (S j).Nonempty := ⟨y, hy⟩
  have hd := (hxs j hne).2
  have hinf : Metric.infDist x (S j) ≤ dist x y := Metric.infDist_le_dist_of_mem hy
  have hj1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjN 1)
  rw [dist_comm]
  linarith

/-- Cantor diagonalization for countably many bounded real sequences. -/
lemma cantor_diag_bounded (f : ℕ → ℕ → ℝ) (B : ℕ → ℝ) (hB : ∀ m j, |f m j| ≤ B m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, ∃ L : ℝ, Tendsto (fun j => f m (φ j)) atTop (nhds L) := by
  -- Construct nested subsequences ψ m : ℕ → ℕ by recursion on m
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ L : ℝ, Tendsto (fun j => f m (ψ (τ j))) atTop (nhds L) := by
    intro m ψ _hψ
    have hmem : ∀ j, f m (ψ j) ∈ Set.Icc (-B m) (B m) := fun j => abs_le.mp (hB m (ψ j))
    obtain ⟨L, _, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨τ, hτ, L, hlim⟩
  -- Build the chain of cumulative subsequences `seq m : ℕ → ℕ`
  let chain : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      let h := hstep m prev.1 prev.2
      ⟨prev.1 ∘ h.choose, prev.2.comp h.choose_spec.1⟩
  -- Wait: keep the link maps `link m` so `chain (m+1) = chain m ∘ link m`!
  let link : ∀ m, {τ : ℕ → ℕ // StrictMono τ} := fun m =>
    ⟨(hstep m (chain m).1 (chain m).2).choose, (hstep m (chain m).1 (chain m).2).choose_spec.1⟩
  have hchain_succ : ∀ m, (chain (m + 1)).1 = (chain m).1 ∘ (link m).1 := fun _ => rfl
  have hchain_lim : ∀ m, ∃ L : ℝ, Tendsto (fun j => f m ((chain (m + 1)).1 j)) atTop (nhds L) :=
    fun m => (hstep m (chain m).1 (chain m).2).choose_spec.2
  -- For any m ≤ k, chain k factors through chain m via a strictly increasing map
  have hfactor : ∀ m k, m ≤ k → ∃ α : ℕ → ℕ, StrictMono α ∧ (chain k).1 = (chain m).1 ∘ α := by
    intro m k hmk
    induction k with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨α, hα, heq⟩ := ih (by omega)
        refine ⟨α ∘ (link k).1, hα.comp (link k).2, ?_⟩
        rw [hchain_succ, heq]; rfl
  -- Diagonal subsequence φ n = (chain n).1 n
  let φ : ℕ → ℕ := fun n => (chain n).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change (chain n).1 n < (chain (n + 1)).1 (n + 1)
    rw [hchain_succ]
    have hle : n + 1 ≤ (link n).1 (n + 1) := (link n).2.id_le (n + 1)
    exact (chain n).2 (by omega)
  refine ⟨φ, hφ_mono, fun m => ?_⟩
  obtain ⟨L, hL⟩ := hchain_lim m
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨max N (m + 1), fun n hn => ?_⟩
  have hge : m + 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨α, hα, heq⟩ := hfactor (m + 1) n hge
  have hφn : φ n = (chain (m + 1)).1 (α n) := by
    change (chain n).1 n = _; rw [heq]; rfl
  rw [hφn]
  have hαn : N ≤ α n := le_trans (le_trans (le_max_left _ _) hn) (hα.id_le n)
  exact hN (α n) hαn

/-- Sequential Hausdorff compactness on `B̄(0, 1) ⊂ ℝ²`. -/
lemma exists_subseq_hausdorff_limit (S : ℕ → Set ℝ²)
    (hcomp : ∀ j, IsCompact (S j)) (hne : ∀ j, (S j).Nonempty)
    (hsub : ∀ j, S j ⊆ Metric.closedBall (0 : ℝ²) 1) :
    ∃ (φ : ℕ → ℕ) (K : Set ℝ²), StrictMono φ ∧ IsCompact K ∧ K.Nonempty ∧
      K ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ TendstoHausdorff (S ∘ φ) K := by
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq ℝ²
  -- Bound |infDist (d m) (S j)| ≤ ‖d m‖ + 1
  have hB : ∀ m j, |Metric.infDist (d m) (S j)| ≤ ‖d m‖ + 1 := by
    intro m j
    rw [abs_of_nonneg Metric.infDist_nonneg]
    obtain ⟨y, hy⟩ := hne j
    have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub j hy
    calc Metric.infDist (d m) (S j) ≤ dist (d m) y := Metric.infDist_le_dist_of_mem hy
      _ ≤ ‖d m‖ + ‖y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ ‖d m‖ + 1 := by linarith
  obtain ⟨φ, hφ_mono, hlim_d⟩ := cantor_diag_bounded (fun m j => Metric.infDist (d m) (S j))
    (fun m => ‖d m‖ + 1) hB
  -- For every x : ℝ², j ↦ infDist x (S (φ j)) is Cauchy (1-Lipschitz + dense sequence d), hence converges!
  have hconv : ∀ x : ℝ², ∃ L : ℝ, Tendsto (fun j => Metric.infDist x (S (φ j))) atTop (nhds L) := by
    intro x
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ : ∃ m, dist x (d m) < ε / 3 := by
      have hmem := Metric.mem_closure_iff.mp (hd_dense.closure_eq ▸ Set.mem_univ x) (ε / 3) (by positivity)
      obtain ⟨_, ⟨m, rfl⟩, hdm⟩ := hmem
      exact ⟨m, hdm⟩
    obtain ⟨L, hL⟩ := hlim_d m
    have hcau := hL.cauchySeq
    rw [Metric.cauchySeq_iff] at hcau
    obtain ⟨N, hN⟩ := hcau (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hlip_i : |Metric.infDist x (S (φ i)) - Metric.infDist (d m) (S (φ i))| ≤ dist x (d m) :=
      abs_infDist_sub_infDist_le _ _ _
    have hlip_j : |Metric.infDist x (S (φ j)) - Metric.infDist (d m) (S (φ j))| ≤ dist x (d m) :=
      abs_infDist_sub_infDist_le _ _ _
    have hdm_ij : |Metric.infDist (d m) (S (φ i)) - Metric.infDist (d m) (S (φ j))| < ε / 3 := by
      simpa [Real.dist_eq] using hN i hi j hj
    rw [Real.dist_eq]
    have htri := abs_sub_le (Metric.infDist x (S (φ i))) (Metric.infDist (d m) (S (φ i))) (Metric.infDist x (S (φ j)))
    have htri2 := abs_sub_le (Metric.infDist (d m) (S (φ i))) (Metric.infDist (d m) (S (φ j))) (Metric.infDist x (S (φ j)))
    rw [abs_sub_comm (Metric.infDist (d m) (S (φ j)))] at htri2
    linarith
  choose g hg using hconv
  -- g is 1-Lipschitz, hence continuous
  have hg_lip : ∀ x y : ℝ², |g x - g y| ≤ dist x y := by
    intro x y
    have hlim : Tendsto (fun j => |Metric.infDist x (S (φ j)) - Metric.infDist y (S (φ j))|) atTop
        (nhds |g x - g y|) := ((hg x).sub (hg y)).abs
    exact le_of_tendsto hlim (Eventually.of_forall fun j => abs_infDist_sub_infDist_le x y _)
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    exact ⟨ε, hε, fun y hy => lt_of_le_of_lt (by rw [Real.dist_eq]; exact hg_lip y x) hy⟩
  let K : Set ℝ² := {x ∈ Metric.closedBall (0 : ℝ²) 1 | g x = 0}
  have hK_sub : K ⊆ Metric.closedBall (0 : ℝ²) 1 := fun _ h => h.1
  have hK_closed : IsClosed K :=
    Metric.isClosed_closedBall.inter (isClosed_eq hg_cont continuous_const)
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℝ²) 1).of_isClosed_subset hK_closed hK_sub
  have hK_ne : K.Nonempty := by
    let xseq : ℕ → ℝ² := fun j => (hne (φ j)).some
    have hx_mem : ∀ j, xseq j ∈ Metric.closedBall (0 : ℝ²) 1 := fun j => hsub (φ j) (hne (φ j)).some_mem
    obtain ⟨x, hx1, τ, hτ, hx_lim⟩ := (isCompact_closedBall (0 : ℝ²) 1).tendsto_subseq hx_mem
    refine ⟨x, hx1, ?_⟩
    have hg0 : Tendsto (fun k => Metric.infDist x (S (φ (τ k)))) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => Metric.infDist_nonneg)
        (fun k => Metric.infDist_le_dist_of_mem (hne (φ (τ k))).some_mem) ?_
      exact (tendsto_iff_dist_tendsto_zero.mp hx_lim).congr fun k => dist_comm _ _
    exact tendsto_nhds_unique ((hg x).comp hτ.tendsto_atTop) hg0
  refine ⟨φ, K, hφ_mono, hK_comp, hK_ne, hK_sub, fun η hη => ?_⟩
  -- Both Hausdorff inclusions hold eventually
  have h1 : ∀ᶠ j in atTop, ∀ p ∈ S (φ j), ∃ q ∈ K, dist p q < η := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    -- Extract a subsequence of points p_k ∈ S (φ (τ k)) with dist(p_k, K) ≥ η
    have hfreq : ∀ N, ∃ j ≥ N, ∃ p ∈ S (φ j), ∀ q ∈ K, η ≤ dist p q := by
      intro N
      obtain ⟨j, hjN, hjp⟩ := Filter.frequently_atTop.mp hnot N
      push Not at hjp
      exact ⟨j, hjN, hjp⟩
    -- Build strictly increasing τ and points y k ∈ S (φ (τ k))
    let build : ℕ → ℕ := Nat.rec (hfreq 0).choose fun _ prev => (hfreq (prev + 1)).choose
    have hbuild_mono : StrictMono build :=
      strictMono_nat_of_lt_succ fun n => lt_of_lt_of_le (Nat.lt_succ_self _) (hfreq (build n + 1)).choose_spec.1
    have hbuild_ex : ∀ k, ∃ p ∈ S (φ (build k)), ∀ q ∈ K, η ≤ dist p q := fun k => by
      cases k with
      | zero => exact (hfreq 0).choose_spec.2
      | succ n => exact (hfreq (build n + 1)).choose_spec.2
    choose y hyS hyK using hbuild_ex
    have hy1 : ∀ k, y k ∈ Metric.closedBall (0 : ℝ²) 1 := fun k => hsub (φ (build k)) (hyS k)
    obtain ⟨y₀, hy₀1, σ, hσ, hy_lim⟩ := (isCompact_closedBall (0 : ℝ²) 1).tendsto_subseq hy1
    have hy₀K : y₀ ∈ K := by
      refine ⟨hy₀1, ?_⟩
      have hlim0 : Tendsto (fun m => Metric.infDist y₀ (S (φ (build (σ m))))) atTop (nhds 0) := by
        refine squeeze_zero (fun _ => Metric.infDist_nonneg)
          (fun m => Metric.infDist_le_dist_of_mem (hyS (σ m))) ?_
        exact (tendsto_iff_dist_tendsto_zero.mp hy_lim).congr fun m => dist_comm _ _
      exact tendsto_nhds_unique ((hg y₀).comp (hbuild_mono.comp hσ).tendsto_atTop) hlim0
    -- Now dist (y (σ m)) y₀ → 0, contradicting η ≤ dist (y (σ m)) y₀!
    rw [Metric.tendsto_atTop] at hy_lim
    obtain ⟨M, hM⟩ := hy_lim η hη
    have hM' : dist (y (σ M)) y₀ < η := hM M le_rfl
    linarith [hyK (σ M) y₀ hy₀K]
  have h2 : ∀ᶠ j in atTop, ∀ q ∈ K, ∃ p ∈ S (φ j), dist q p < η := by
    -- Cover compact K by finitely many open balls of radius η / 3
    have hcov : K ⊆ ⋃ q ∈ K, Metric.ball q (η / 3) := fun q hq =>
      Set.mem_biUnion hq (Metric.mem_ball_self (by positivity))
    obtain ⟨F, hFK, hFfin, hFcov⟩ := hK_comp.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hcov
    have hF_ev : ∀ q ∈ F, ∀ᶠ j in atTop, Metric.infDist q (S (φ j)) < η / 3 := by
      intro q hqF
      have hqK : q ∈ K := hFK hqF
      have hlim := hg q
      rw [hqK.2] at hlim
      exact (Metric.tendsto_nhds.mp hlim (η / 3) (by positivity)).mono fun j hj => by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hj; exact hj
    have hall_ev : ∀ᶠ j in atTop, ∀ q ∈ F, Metric.infDist q (S (φ j)) < η / 3 :=
      hFfin.eventually_all.mpr hF_ev
    refine hall_ev.mono fun j hj q hqK => ?_
    obtain ⟨q₀, hq₀F, hqq₀⟩ := Set.mem_iUnion₂.mp (hFcov hqK)
    have hinf := hj q₀ hq₀F
    obtain ⟨p, hpS, hq₀p⟩ : ∃ p ∈ S (φ j), dist q₀ p < η / 2 := by
      have := (Metric.infDist_lt_iff (hne (φ j))).mp (lt_trans hinf (by linarith : η / 3 < η / 2))
      exact this
    refine ⟨p, hpS, ?_⟩
    calc dist q p ≤ dist q q₀ + dist q₀ p := dist_triangle q q₀ p
      _ < η / 3 + η / 2 := add_lt_add (Metric.mem_ball.mp hqq₀) hq₀p
      _ < η := by linarith
  refine (h1.and h2).mono fun j hj => ⟨hj.1, fun q hq => ?_⟩
  obtain ⟨p, hp, hd⟩ := hj.2 q hq
  exact ⟨p, hp, by rw [dist_comm]; exact hd⟩

/-! ### Weak sequential compactness on `B̄(0, 1)` via Prokhorov's theorem -/

/-- Weak sequential compactness for probability measures supported on `B̄(0, 1) ⊂ ℝ²`. -/
lemma exists_subseq_weak_limit (μ : ℕ → Measure ℝ²) (hprob : ∀ j, IsProbabilityMeasure (μ j))
    (hsupp : ∀ j, μ j (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0) :
    ∃ (φ : ℕ → ℕ) (ν : Measure ℝ²) (hν : IsProbabilityMeasure ν), StrictMono φ ∧
      ν (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0 ∧
      Tendsto (β := ProbabilityMeasure ℝ²) (fun j => (⟨μ (φ j), hprob (φ j)⟩ : ProbabilityMeasure ℝ²)) atTop
        (nhds (⟨ν, hν⟩ : ProbabilityMeasure ℝ²)) := by
  let P : ℕ → ProbabilityMeasure ℝ² := fun j => ⟨μ j, hprob j⟩
  let S : Set (ProbabilityMeasure ℝ²) := Set.range P
  have htight : IsTightMeasureSet {m : Measure ℝ² | ∃ p ∈ S, (p : Measure ℝ²) = m} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨Metric.closedBall (0 : ℝ²) 1, isCompact_closedBall 0 1, ?_⟩
    rintro m ⟨p, ⟨j, rfl⟩, rfl⟩
    change μ j (Metric.closedBall (0 : ℝ²) 1)ᶜ ≤ ε
    rw [hsupp j]
    exact zero_le
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htight
  have hmem : ∀ j, P j ∈ closure S := fun j => subset_closure ⟨j, rfl⟩
  obtain ⟨νP, _, φ, hφ_mono, hlim⟩ := hcomp.isSeqCompact hmem
  have hν_supp : (νP : Measure ℝ²) (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0 := by
    -- Closed ball complement is open, so by Portmanteau liminf inequality:
    -- ν(U) ≤ liminf μ_{φ j}(U) = 0!
    have hopen : IsOpen (Metric.closedBall (0 : ℝ²) 1)ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
    have h0 : Filter.liminf (fun i => (((P ∘ φ) i : ProbabilityMeasure ℝ²) : Measure ℝ²)
        (Metric.closedBall (0 : ℝ²) 1)ᶜ) atTop = 0 := by
      have hz : ∀ i, (((P ∘ φ) i : ProbabilityMeasure ℝ²) : Measure ℝ²)
          (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0 := fun i => hsupp (φ i)
      simp only [hz, Filter.liminf_const]
    exact le_antisymm (hle.trans h0.le) zero_le
  exact ⟨φ, νP.toMeasure, νP.prop, hφ_mono, hν_supp, hlim⟩

/-! ### Piecewise-linear ramp function for squared-distance distribution equality -/

/-- Continuous ramp function `φ_{r, η}(t) = max 0 (min 1 ((r + η - t) / η))`. -/
noncomputable def rampFn (r η t : ℝ) : ℝ :=
  max 0 (min 1 ((r + η - t) / η))

lemma rampFn_continuous (r η : ℝ) : Continuous (rampFn r η) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const η))

lemma rampFn_nonneg (r η t : ℝ) : 0 ≤ rampFn r η t := le_max_left _ _

lemma rampFn_le_one (r η t : ℝ) : rampFn r η t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma rampFn_eq_one_of_le {r η t : ℝ} (hη : 0 < η) (ht : t ≤ r) : rampFn r η t = 1 := by
  unfold rampFn
  have h1 : 1 ≤ (r + η - t) / η := (one_le_div hη).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma rampFn_eq_zero_of_ge {r η t : ℝ} (hη : 0 < η) (ht : r + η ≤ t) : rampFn r η t = 0 := by
  unfold rampFn
  have h0 : (r + η - t) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hη)
  rw [min_eq_right (le_trans h0 zero_le_one), max_eq_left h0]

lemma rampFn_lipschitz {r η : ℝ} (hη : 0 < η) (a b : ℝ) :
    |rampFn r η a - rampFn r η b| ≤ |a - b| / η := by
  unfold rampFn
  have hmax : |max 0 (min 1 ((r + η - a) / η)) - max 0 (min 1 ((r + η - b) / η))| ≤
      |min 1 ((r + η - a) / η) - min 1 ((r + η - b) / η)| := by
    have h := abs_max_sub_max_le_max (0 : ℝ) (min 1 ((r + η - a) / η)) 0 (min 1 ((r + η - b) / η))
    rwa [sub_self, abs_zero,
      max_eq_right (abs_nonneg (min 1 ((r + η - a) / η) - min 1 ((r + η - b) / η)))] at h
  have hmin : |min 1 ((r + η - a) / η) - min 1 ((r + η - b) / η)| ≤
      |(r + η - a) / η - (r + η - b) / η| := by
    have h := abs_min_sub_min_le_max (1 : ℝ) ((r + η - a) / η) 1 ((r + η - b) / η)
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg ((r + η - a) / η - (r + η - b) / η))] at h
  have huv : |(r + η - a) / η - (r + η - b) / η| = |a - b| / η := by
    rw [← sub_div, abs_div, abs_of_pos hη, show r + η - a - (r + η - b) = -(a - b) by ring, abs_neg]
  linarith

/-- Key integral representation of `rampFn`: for `r ≥ 0`, `η > 0`, `t ≥ 0`,
`rampFn r η t = η⁻¹ * ∫ s in Set.Icc r (r + η), (if t ≤ s then (1 : ℝ) else 0)`. -/
lemma rampFn_eq_avg_indicator {r η t : ℝ} (hη : 0 < η) :
    rampFn r η t = η⁻¹ * ∫ s in Set.Icc r (r + η), (if t ≤ s then (1 : ℝ) else 0) := by
  rcases le_or_gt t r with htr | htr
  · rw [rampFn_eq_one_of_le hη htr]
    have hcongr : Set.EqOn (fun s => if t ≤ s then (1 : ℝ) else 0) (fun _ => 1) (Set.Icc r (r + η)) :=
      fun s hs => by simp [le_trans htr hs.1]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one]
    have : r + η - r = η := by ring
    rw [this, inv_mul_cancel₀ (ne_of_gt hη)]
  · rcases le_or_gt (r + η) t with ht2 | ht2
    · rw [rampFn_eq_zero_of_ge hη ht2]
      have h0 : ∫ s in Set.Icc r (r + η), (if t ≤ s then (1 : ℝ) else 0) = 0 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
        have hcon : Set.EqOn (fun s => if t ≤ s then (1 : ℝ) else 0) (fun _ => 0) (Set.Ioo r (r + η)) :=
          fun s hs => by simp [not_le.mpr (lt_of_lt_of_le hs.2 ht2)]
        rw [setIntegral_congr_fun measurableSet_Ioo hcon, setIntegral_const, smul_zero]
      rw [h0, mul_zero]
    · -- r < t < r + η: indicator is 1 on [t, r + η] and 0 on [r, t)
      have h1 : rampFn r η t = (r + η - t) / η := by
        unfold rampFn
        have hlt1 : (r + η - t) / η ≤ 1 := (div_le_one hη).mpr (by linarith)
        have hgt0 : 0 ≤ (r + η - t) / η := div_nonneg (by linarith) (le_of_lt hη)
        rw [min_eq_right hlt1, max_eq_right hgt0]
      rw [h1]
      have hsplit : Set.Icc r (r + η) = Set.Ico r t ∪ Set.Icc t (r + η) := by
        ext s; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
        constructor
        · intro ⟨h1, h2⟩; rcases lt_or_ge s t with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, by linarith⟩; exact ⟨by linarith, h2⟩
      have hdisj : Disjoint (Set.Ico r t) (Set.Icc t (r + η)) := by
        rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.2, h2.1]
      have hint1 : IntegrableOn (fun s => if t ≤ s then (1 : ℝ) else 0) (Set.Ico r t) volume := by
        refine (integrableOn_const measure_Ico_lt_top.ne :
          IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ico r t) volume).congr_fun (fun s hs => ?_) measurableSet_Ico
        simp [not_le.mpr hs.2]
      have hint2 : IntegrableOn (fun s => if t ≤ s then (1 : ℝ) else 0) (Set.Icc t (r + η)) volume := by
        refine (integrableOn_const measure_Icc_lt_top.ne :
          IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc t (r + η)) volume).congr_fun (fun s hs => ?_) measurableSet_Icc
        simp [hs.1]
      rw [hsplit, setIntegral_union hdisj measurableSet_Icc hint1 hint2]
      have hI1 : ∫ s in Set.Ico r t, (if t ≤ s then (1 : ℝ) else 0) = 0 := by
        have hc : Set.EqOn (fun s => if t ≤ s then (1 : ℝ) else 0) (fun _ => 0) (Set.Ico r t) :=
          fun s hs => by simp [not_le.mpr hs.2]
        rw [setIntegral_congr_fun measurableSet_Ico hc, setIntegral_const, smul_zero]
      have hI2 : ∫ s in Set.Icc t (r + η), (if t ≤ s then (1 : ℝ) else 0) = r + η - t := by
        have hc : Set.EqOn (fun s => if t ≤ s then (1 : ℝ) else 0) (fun _ => 1) (Set.Icc t (r + η)) :=
          fun s hs => by simp [hs.1]
        rw [setIntegral_congr_fun measurableSet_Icc hc, setIntegral_const,
          Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one]
      rw [hI1, hI2, zero_add, div_eq_inv_mul]

/-- Fubini difference bound for `rampFn` applied to squared distances:
`|∫ rampFn r η (‖p - z‖²) dμ(z) - ∫ rampFn r η (‖q - z‖²) dμ(z)| ≤ diskDiscrep μ S`. -/
lemma abs_integral_rampFn_sub_le (μ : Measure ℝ²) [IsProbabilityMeasure μ] {S : Set ℝ²}
    {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S) {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η) :
    |(∫ z, rampFn r η (dist p z ^ 2) ∂μ) - (∫ z, rampFn r η (dist q z ^ 2) ∂μ)| ≤
      diskDiscrep μ S := by
  let ν : Measure ℝ := volume.restrict (Set.Icc r (r + η))
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hfub : ∀ x : ℝ², ∫ z, rampFn r η (dist x z ^ 2) ∂μ =
      η⁻¹ * ∫ s in Set.Icc r (r + η), (μ (Metric.closedBall x (Real.sqrt s))).toReal := by
    intro x
    let A : Set (ℝ² × ℝ) := {zs | dist x zs.1 ^ 2 ≤ zs.2}
    have hA : MeasurableSet A :=
      measurableSet_le ((continuous_const.dist continuous_fst).pow 2).measurable continuous_snd.measurable
    have hf_int : Integrable (A.indicator (fun _ => (1 : ℝ))) (μ.prod ν) :=
      Integrable.indicator (integrable_const 1) hA
    have hswap := MeasureTheory.integral_integral_swap
      (f := fun z s => A.indicator (fun _ => (1 : ℝ)) (z, s)) hf_int
    have hL : ∫ z, rampFn r η (dist x z ^ 2) ∂μ =
        η⁻¹ * ∫ z, ∫ s, A.indicator (fun _ => (1 : ℝ)) (z, s) ∂ν ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae (Eventually.of_forall fun z => ?_)
      rw [rampFn_eq_avg_indicator hη]
      congr 1
    have hR : ∫ s, ∫ z, A.indicator (fun _ => (1 : ℝ)) (z, s) ∂μ ∂ν =
        ∫ s in Set.Icc r (r + η), (μ (Metric.closedBall x (Real.sqrt s))).toReal := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      dsimp only
      have hs0 : 0 ≤ s := le_trans hr hs.1
      have hset : {z : ℝ² | dist x z ^ 2 ≤ s} = Metric.closedBall x (Real.sqrt s) := by
        ext z
        simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_comm z x]
        rw [Real.le_sqrt dist_nonneg hs0]
      have hfun : (fun z => A.indicator (fun _ => (1 : ℝ)) (z, s)) =
          (Metric.closedBall x (Real.sqrt s)).indicator (fun _ => (1 : ℝ)) := by
        ext z; simp [A, Set.indicator, ← hset]
      rw [hfun, integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
        Measure.real, smul_eq_mul, mul_one]
    rw [hL, hswap, hR]
  rw [hfub p, hfub q, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hη)]
  have hint_fn : ∀ x : ℝ², IntegrableOn (fun s => (μ (Metric.closedBall x (Real.sqrt s))).toReal)
      (Set.Icc r (r + η)) volume := by
    intro x
    let A : Set (ℝ² × ℝ) := {zs | dist x zs.1 ^ 2 ≤ zs.2}
    have hA : MeasurableSet A :=
      measurableSet_le ((continuous_const.dist continuous_fst).pow 2).measurable continuous_snd.measurable
    have hf_int : Integrable (A.indicator (fun _ => (1 : ℝ))) (μ.prod ν) :=
      Integrable.indicator (integrable_const 1) hA
    have h1 : IntegrableOn (fun s => ∫ z, A.indicator (fun _ => (1 : ℝ)) (z, s) ∂μ)
        (Set.Icc r (r + η)) volume := hf_int.integral_prod_right
    refine h1.congr_fun (fun s hs => ?_) measurableSet_Icc
    dsimp only
    have hs0 : 0 ≤ s := le_trans hr hs.1
    have hset : {z : ℝ² | dist x z ^ 2 ≤ s} = Metric.closedBall x (Real.sqrt s) := by
      ext z; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_comm z x]
      rw [Real.le_sqrt dist_nonneg hs0]
    have hfun : (fun z => A.indicator (fun _ => (1 : ℝ)) (z, s)) =
        (Metric.closedBall x (Real.sqrt s)).indicator (fun _ => (1 : ℝ)) := by
      ext z; simp [A, Set.indicator, ← hset]
    rw [hfun, integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
      Measure.real, smul_eq_mul, mul_one]
  rw [← integral_sub (hint_fn p) (hint_fn q)]
  calc η⁻¹ * |∫ s in Set.Icc r (r + η),
          ((μ (Metric.closedBall p (Real.sqrt s))).toReal -
           (μ (Metric.closedBall q (Real.sqrt s))).toReal)|
      ≤ η⁻¹ * ∫ s in Set.Icc r (r + η),
          |(μ (Metric.closedBall p (Real.sqrt s))).toReal -
           (μ (Metric.closedBall q (Real.sqrt s))).toReal| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (le_of_lt (inv_pos.mpr hη))
    _ ≤ η⁻¹ * ∫ _s in Set.Icc r (r + η), diskDiscrep μ S := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos.mpr hη))
        exact setIntegral_mono_on ((hint_fn p).sub (hint_fn q)).abs
          (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
          fun s _ => abs_closedBall_sub_le_diskDiscrep μ hp hq (Real.sqrt_nonneg s)
    _ = diskDiscrep μ S := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
          show r + η - r = η by ring, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hη), one_mul]

/-- Passing to the limit: if `(S_j, μ_j) → (K, ν)` with `diskDiscrep μ_j S_j → 0`, then
`ν(B̄(p, r)) = ν(B̄(q, r))` for all `p, q ∈ K` and `r ≥ 0`. -/
lemma eq_closedBall_measure_of_limit {S : ℕ → Set ℝ²} {μ : ℕ → Measure ℝ²}
    (hprob : ∀ j, IsProbabilityMeasure (μ j))
    (hsupp : ∀ j, μ j (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0)
    {K : Set ℝ²} {ν : Measure ℝ²} [IsProbabilityMeasure ν]
    (hν_supp : ν (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0)
    (hH : TendstoHausdorff S K)
    (hW : Tendsto (β := ProbabilityMeasure ℝ²) (fun j => (⟨μ j, hprob j⟩ : ProbabilityMeasure ℝ²)) atTop (nhds (⟨ν, by assumption⟩ : ProbabilityMeasure ℝ²)))
    (hε : Tendsto (fun j => diskDiscrep (μ j) (S j)) atTop (nhds 0))
    {p q : ℝ²} (hp : p ∈ K) (hq : q ∈ K) {r : ℝ} (hr : 0 ≤ r) :
    (ν (Metric.closedBall p r)).toReal = (ν (Metric.closedBall q r)).toReal := by
  -- Step 1: Choose p_j, q_j ∈ S_j converging to p, q
  have hex_seq : ∀ x ∈ K, ∃ xs : ℕ → ℝ², (∀ᶠ j in atTop, xs j ∈ S j) ∧ Tendsto xs atTop (nhds x) :=
    fun x hx => exists_seq_of_tendstoHausdorff hH hx
  obtain ⟨ps, hps_mem, hps_lim⟩ := hex_seq p hp
  obtain ⟨qs, hqs_mem, hqs_lim⟩ := hex_seq q hq
  -- Step 2: For every η > 0, ∫ rampFn (r^2) η (dist p z ^ 2) dν = ∫ rampFn (r^2) η (dist q z ^ 2) dν
  have hramp_eq : ∀ η > 0,
      ∫ z, rampFn (r ^ 2) η (dist p z ^ 2) ∂ν = ∫ z, rampFn (r ^ 2) η (dist q z ^ 2) ∂ν := by
    intro η hη
    -- Uniform Lipschitz bound for rampFn (r^2) η (dist x z ^ 2) on z ∈ B̄(0, 1):
    -- |rampFn s₁ - rampFn s₂| ≤ |s₁ - s₂| / η
    have hramp_lip : ∀ a b : ℝ, |rampFn (r ^ 2) η a - rampFn (r ^ 2) η b| ≤ |a - b| / η :=
      rampFn_lipschitz hη
    -- Show ∫ rampFn(dist (ps j) z ^ 2) dμ_j → ∫ rampFn(dist p z ^ 2) dν
    have hlim_seq : ∀ (x : ℝ²) (xs : ℕ → ℝ²), Tendsto xs atTop (nhds x) →
        Tendsto (fun j => ∫ z, rampFn (r ^ 2) η (dist (xs j) z ^ 2) ∂(μ j)) atTop
          (nhds (∫ z, rampFn (r ^ 2) η (dist x z ^ 2) ∂ν)) := by
      intro x xs hxs
      -- Split into: (∫ f_{xs j} dμ_j - ∫ f_x dμ_j) → 0 AND ∫ f_x dμ_j → ∫ f_x dν
      let fx : BoundedContinuousFunction ℝ² ℝ :=
        ⟨⟨fun z => rampFn (r ^ 2) η (dist x z ^ 2),
          (rampFn_continuous _ _).comp ((continuous_const.dist continuous_id).pow 2)⟩,
         1, fun z₁ z₂ => by
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [rampFn_nonneg (r ^ 2) η (dist x z₁ ^ 2), rampFn_le_one (r ^ 2) η (dist x z₁ ^ 2),
            rampFn_nonneg (r ^ 2) η (dist x z₂ ^ 2), rampFn_le_one (r ^ 2) η (dist x z₂ ^ 2)]⟩
      have hweak : Tendsto (fun j => ∫ z, fx z ∂(μ j)) atTop (nhds (∫ z, fx z ∂ν)) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hW) fx
      have hdiff0 : Tendsto (fun j => (∫ z, rampFn (r ^ 2) η (dist (xs j) z ^ 2) ∂(μ j)) -
          (∫ z, fx z ∂(μ j))) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        have hxs_ev : ∀ᶠ j in atTop, dist (xs j) x < min 1 (δ * η / (2 * (‖x‖ + 2))) := by
          have hpos : 0 < min 1 (δ * η / (2 * (‖x‖ + 2))) :=
            lt_min zero_lt_one (div_pos (mul_pos hδ hη) (by positivity))
          exact Metric.tendsto_nhds.mp hxs _ hpos
        obtain ⟨N, hN⟩ := eventually_atTop.mp hxs_ev
        refine ⟨N, fun j hj => ?_⟩
        haveI := hprob j
        have hdx := hN j hj
        have hdx1 : dist (xs j) x < 1 := lt_of_lt_of_le hdx (min_le_left _ _)
        have hdx2 : dist (xs j) x < δ * η / (2 * (‖x‖ + 2)) := lt_of_lt_of_le hdx (min_le_right _ _)
        have hint1 : Integrable (fun z => rampFn (r ^ 2) η (dist (xs j) z ^ 2)) (μ j) :=
          Integrable.of_bound ((rampFn_continuous _ _).comp ((continuous_const.dist continuous_id).pow 2)).aestronglyMeasurable
            1 (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (rampFn_nonneg _ _ _)]; exact rampFn_le_one _ _ _)
        have hint2 : Integrable (fun z => fx z) (μ j) :=
          Integrable.of_bound fx.continuous.aestronglyMeasurable
            1 (Eventually.of_forall fun z => by
              change |rampFn (r ^ 2) η (dist x z ^ 2)| ≤ 1
              rw [abs_of_nonneg (rampFn_nonneg _ _ _)]; exact rampFn_le_one _ _ _)
        rw [Real.dist_eq, sub_zero, ← integral_sub hint1 hint2]
        have hae : ∀ᵐ z ∂(μ j), z ∈ Metric.closedBall (0 : ℝ²) 1 := by rw [ae_iff]; exact hsupp j
        have hpt : ∀ᵐ z ∂(μ j), |rampFn (r ^ 2) η (dist (xs j) z ^ 2) - fx z| ≤
            dist (xs j) x * (2 * (‖x‖ + 2)) / η := by
          filter_upwards [hae] with z hz
          have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
          have hxz : dist x z ≤ ‖x‖ + 1 := by
            rw [dist_eq_norm]; exact le_trans (norm_sub_le _ _) (by linarith)
          have hxs_z : dist (xs j) z ≤ ‖x‖ + 2 := by
            calc dist (xs j) z ≤ dist (xs j) x + dist x z := dist_triangle _ _ _
              _ ≤ 1 + (‖x‖ + 1) := by linarith
              _ = ‖x‖ + 2 := by ring
          have hsq : |dist (xs j) z ^ 2 - dist x z ^ 2| ≤ dist (xs j) x * (2 * (‖x‖ + 2)) := by
            have hfac : dist (xs j) z ^ 2 - dist x z ^ 2 =
                (dist (xs j) z - dist x z) * (dist (xs j) z + dist x z) := by ring
            rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ dist (xs j) z + dist x z)]
            have htr : |dist (xs j) z - dist x z| ≤ dist (xs j) x := abs_dist_sub_le _ _ _
            exact mul_le_mul htr (by linarith) (by positivity) dist_nonneg
          calc |rampFn (r ^ 2) η (dist (xs j) z ^ 2) - fx z|
              ≤ |dist (xs j) z ^ 2 - dist x z ^ 2| / η := hramp_lip _ _
            _ ≤ dist (xs j) x * (2 * (‖x‖ + 2)) / η := div_le_div_of_nonneg_right hsq (le_of_lt hη)
        calc |∫ z, (rampFn (r ^ 2) η (dist (xs j) z ^ 2) - fx z) ∂(μ j)|
            ≤ ∫ z, |rampFn (r ^ 2) η (dist (xs j) z ^ 2) - fx z| ∂(μ j) := abs_integral_le_integral_abs
          _ ≤ ∫ _z, (dist (xs j) x * (2 * (‖x‖ + 2)) / η) ∂(μ j) :=
              integral_mono_ae (hint1.sub hint2).abs (integrable_const _) hpt
          _ = dist (xs j) x * (2 * (‖x‖ + 2)) / η := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
          _ < δ := by
              rw [div_lt_iff₀ hη]
              have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖x‖ + 2))).mp hdx2
              linarith
      have hadd := hdiff0.add hweak
      rw [zero_add] at hadd
      exact hadd.congr fun j => sub_add_cancel _ _
    have hlim_p := hlim_seq p ps hps_lim
    have hlim_q := hlim_seq q qs hqs_lim
    have hdiff_lim : Tendsto (fun j => |(∫ z, rampFn (r ^ 2) η (dist (ps j) z ^ 2) ∂(μ j)) -
        (∫ z, rampFn (r ^ 2) η (dist (qs j) z ^ 2) ∂(μ j))|) atTop
        (nhds |(∫ z, rampFn (r ^ 2) η (dist p z ^ 2) ∂ν) -
               (∫ z, rampFn (r ^ 2) η (dist q z ^ 2) ∂ν)|) := (hlim_p.sub hlim_q).abs
    have hle0 : |(∫ z, rampFn (r ^ 2) η (dist p z ^ 2) ∂ν) -
        (∫ z, rampFn (r ^ 2) η (dist q z ^ 2) ∂ν)| ≤ 0 := by
      refine le_of_tendsto_of_tendsto hdiff_lim hε ?_
      filter_upwards [hps_mem, hqs_mem] with j hpj hqj
      haveI := hprob j
      exact abs_integral_rampFn_sub_le (μ j) hpj hqj (sq_nonneg r) hη
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  -- Step 3: Let η = 1/(k+1) ↓ 0 by Dominated Convergence: rampFn (r^2) (1/(k+1)) (dist x z ^ 2) → 1_{B̄(x, r)}(z)
  have hdct : ∀ x : ℝ², Tendsto (fun k : ℕ => ∫ z, rampFn (r ^ 2) (1 / ((k : ℝ) + 1)) (dist x z ^ 2) ∂ν)
      atTop (nhds (ν (Metric.closedBall x r)).toReal) := by
    intro x
    have htarget : (ν (Metric.closedBall x r)).toReal =
        ∫ z, (Metric.closedBall x r).indicator (fun _ => (1 : ℝ)) z ∂ν := by
      rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
        Measure.real, smul_eq_mul, mul_one]
    rw [htarget]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => ((rampFn_continuous _ _).comp ((continuous_const.dist continuous_id).pow 2)).aestronglyMeasurable)
      (integrable_const 1)
      (fun k => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rampFn_nonneg _ _ _)]; exact rampFn_le_one _ _ _)
      (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Metric.closedBall x r
    · have hle : dist x z ^ 2 ≤ r ^ 2 := by
        have hd : dist x z ≤ r := by simpa [Metric.mem_closedBall, dist_comm] using hz
        nlinarith [dist_nonneg (x := x) (y := z)]
      have hconst : (fun k : ℕ => rampFn (r ^ 2) (1 / ((k : ℝ) + 1)) (dist x z ^ 2)) = fun _ => 1 := by
        ext k; exact rampFn_eq_one_of_le (by positivity) hle
      rw [hconst, Set.indicator_of_mem hz]
      exact tendsto_const_nhds
    · have hgt : r ^ 2 < dist x z ^ 2 := by
        have hd : r < dist x z := by
          rw [Metric.mem_closedBall, dist_comm, not_le] at hz; exact hz
        nlinarith [dist_nonneg (x := x) (y := z)]
      rw [Set.indicator_of_notMem hz]
      obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun k hk => ?_
      apply rampFn_eq_zero_of_ge (by positivity)
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      linarith
  have heq_seq : (fun k : ℕ => ∫ z, rampFn (r ^ 2) (1 / ((k : ℝ) + 1)) (dist p z ^ 2) ∂ν) =
      (fun k : ℕ => ∫ z, rampFn (r ^ 2) (1 / ((k : ℝ) + 1)) (dist q z ^ 2) ∂ν) := by
    ext k; exact hramp_eq (1 / ((k : ℝ) + 1)) (by positivity)
  have hp' := hdct p
  rw [heq_seq] at hp'
  exact tendsto_nhds_unique hp' (hdct q)

/-! ### Uniform measure on `C_r` and identification of infinite limits -/

/-- The circle of radius `r` centered at `0` in `ℝ²`. -/
def circleSet (r : ℝ) : Set ℝ² := {x : ℝ² | ‖x‖ = r}

/-- Parametrization of `C_r`: `θ ↦ c2e (r * exp (i θ))`. -/
noncomputable def circleParam (r : ℝ) (θ : ℝ) : ℝ² :=
  c2e ((r : ℂ) * Complex.exp (↑θ * Complex.I))

lemma continuous_circleParam (r : ℝ) : Continuous (circleParam r) := by
  unfold circleParam
  exact e2cLIE.symm.continuous.comp
    (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))

lemma norm_circleParam {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖circleParam r θ‖ = r := by
  unfold circleParam
  rw [norm_c2e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Angle in `[0, 2π)` of a point `x : ℝ²`. -/
noncomputable def ang0 (x : ℝ²) : ℝ :=
  let a := Complex.arg (e2c x)
  if 0 ≤ a then a else a + 2 * Real.pi

lemma ang0_mem_Ico (x : ℝ²) : ang0 x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  unfold ang0
  set a := Complex.arg (e2c x)
  have h1 : -Real.pi < a := Complex.neg_pi_lt_arg (e2c x)
  have h2 : a ≤ Real.pi := Complex.arg_le_pi (e2c x)
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte]; exact ⟨ha, by linarith [Real.pi_pos]⟩
  · simp only [ha, ↓reduceIte]; push Not at ha; exact ⟨by linarith [Real.pi_pos], by linarith⟩

lemma ang0_angle_eq (x : ℝ²) : ((ang0 x : ℝ) : Real.Angle) = angOf x := by
  unfold ang0 angOf
  by_cases ha : 0 ≤ Complex.arg (e2c x)
  · simp [ha]
  · simp [ha, Real.Angle.coe_add, Real.Angle.coe_two_pi]

lemma measurable_ang0 : Measurable ang0 := by
  unfold ang0
  have harg : Measurable fun x : ℝ² => Complex.arg (e2c x) :=
    Complex.measurable_arg.comp e2cLIE.continuous.measurable
  exact Measurable.ite (measurableSet_le measurable_const harg) harg (harg.add measurable_const)

lemma circleParam_ang0 {r : ℝ} (hr : 0 < r) {x : ℝ²} (hx : ‖x‖ = r) :
    circleParam r (ang0 x) = x := by
  apply e2c_injective
  unfold circleParam
  rw [e2c_c2e]
  have h1 := Complex.norm_mul_exp_arg_mul_I (e2c x)
  rw [norm_e2c, hx] at h1
  unfold ang0
  by_cases ha : 0 ≤ Complex.arg (e2c x)
  · simp only [ha, ↓reduceIte]; exact h1
  · simp only [ha, ↓reduceIte]
    have hexp : Complex.exp ((↑(Complex.arg (e2c x) + 2 * Real.pi)) * Complex.I) =
        Complex.exp (↑(Complex.arg (e2c x)) * Complex.I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]; exact h1

lemma ang0_circleParam {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ < 2 * Real.pi) :
    ang0 (circleParam r θ) = θ := by
  have hcoe : ((ang0 (circleParam r θ) : ℝ) : Real.Angle) = (θ : Real.Angle) := by
    rw [ang0_angle_eq]
    unfold angOf circleParam
    rw [e2c_c2e, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
    exact Real.Angle.coe_toReal (θ : Real.Angle)
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
  have hmem := ang0_mem_Ico (circleParam r θ)
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hmem.1, hθ2]
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
      nlinarith [hmem.2, hθ0]
  rw [hm0] at hm; simp at hm; linarith

/-- Uniform probability measure on `[0, 2π)`. -/
noncomputable def unifAngleMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))

instance : IsProbabilityMeasure unifAngleMeasure := by
  refine ⟨?_⟩
  unfold unifAngleMeasure
  simp only [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Real.volume_Ico, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
    ENNReal.ofReal_one]

/-- Uniform probability measure `σ_r` on the circle `C_r` of radius `r`. -/
noncomputable def uniformCircleMeasure (r : ℝ) : Measure ℝ² :=
  unifAngleMeasure.map (circleParam r)

instance (r : ℝ) : IsProbabilityMeasure (uniformCircleMeasure r) :=
  ⟨by rw [uniformCircleMeasure, Measure.map_apply (continuous_circleParam r).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- If a probability measure `λ` supported on `[0, 2π)` has `λ(circArc θ t) = t / π` for all
`θ ∈ ℝ` and `0 ≤ t ≤ π / 2`, then `λ = unifAngleMeasure`. -/
lemma eq_unifAngleMeasure_of_circArc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ = 0)
    (harc : ∀ θ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 → (μ (circArc θ t)).toReal = t / Real.pi) :
    μ = unifAngleMeasure := by
  have hpi := Real.pi_pos
  -- First note every singleton has μ-mass 0 (take t = 0)
  have hatom0 : ∀ x : ℝ, μ {x} = 0 := by
    intro x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
    · have hsub : ({x} : Set ℝ) ⊆ circArc x 0 := by
        intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
        exact ⟨hx, by simp [distT]⟩
      have h0 : (μ (circArc x 0)).toReal = 0 := by simpa using harc x 0 le_rfl (by linarith)
      have hmu0 : μ (circArc x 0) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
      exact measure_mono_null hsub hmu0
    · exact measure_mono_null (Set.singleton_subset_iff.mpr hx) hsupp
  -- For any a ≤ b in [0, 2π] with b - a ≤ π, μ(Ioc a b) = (b - a) / (2π)
  have hIoc_short : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi → b - a ≤ Real.pi →
      (μ (Set.Ioc a b)).toReal = (b - a) / (2 * Real.pi) := by
    intro a b ha hab hb hlen
    set m := (a + b) / 2 with hm_def
    set t := (b - a) / 2 with ht_def
    have hsub1 : Set.Ioc a b \ {2 * Real.pi} ⊆ circArc m t := by
      intro x ⟨⟨hx1, hx2⟩, hxne⟩
      have hx_mem : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith, lt_of_le_of_ne (le_trans hx2 hb) hxne⟩
      refine ⟨hx_mem, ?_⟩
      exact le_trans (distT_coe_le_abs_sub x m) (abs_le.mpr ⟨by linarith [hm_def, ht_def], by linarith [hm_def, ht_def]⟩)
    have hsub2' : circArc m t ⊆ Set.Ioc a b ∪ {a} ∪ {0} := by
      intro x ⟨hx, hd⟩
      by_cases hx0 : x = 0
      · exact Or.inr hx0
      obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ :=
        (distT_le_iff_exists_mem_Icc (by linarith [ht_def]) (by linarith [ht_def])).mp hd
      have h1 : m - t = a := by rw [hm_def, ht_def]; ring
      have h2 : m + t = b := by ring
      rw [h1] at hy1; rw [h2] at hy2
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hxy
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          have : x = 0 := by nlinarith [hx.1, hy2, hb]
          exact hx0 this
        · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
          nlinarith [hx.2, hy1, ha]
      rw [hk0] at hk; simp at hk
      have hxy' : x = y := by linarith
      subst hxy'
      left
      rcases eq_or_lt_of_le hy1 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hlt, hy2⟩
    have hle1 : μ (Set.Ioc a b) ≤ μ (circArc m t) := by
      calc μ (Set.Ioc a b) ≤ μ ((Set.Ioc a b \ {2 * Real.pi}) ∪ {2 * Real.pi}) :=
            measure_mono fun x hx => by by_cases h : x = 2 * Real.pi; exact Or.inr h; exact Or.inl ⟨hx, h⟩
        _ ≤ μ (Set.Ioc a b \ {2 * Real.pi}) + μ {2 * Real.pi} := measure_union_le _ _
        _ = μ (Set.Ioc a b \ {2 * Real.pi}) := by rw [hatom0, add_zero]
        _ ≤ μ (circArc m t) := measure_mono hsub1
    have hle2 : μ (circArc m t) ≤ μ (Set.Ioc a b) := by
      calc μ (circArc m t) ≤ μ (Set.Ioc a b ∪ {a} ∪ {0}) := measure_mono hsub2'
        _ ≤ μ (Set.Ioc a b ∪ {a}) + μ {0} := measure_union_le _ _
        _ ≤ μ (Set.Ioc a b) + μ {a} + μ {0} := add_le_add (measure_union_le _ _) le_rfl
        _ = μ (Set.Ioc a b) := by rw [hatom0, hatom0, add_zero, add_zero]
    rw [le_antisymm hle1 hle2, harc m t (by linarith [ht_def]) (by linarith [ht_def])]
    rw [ht_def]; field_simp
  -- Now prove μ (Set.Ioc a b) = unifAngleMeasure (Set.Ioc a b) for ALL a < b in ℝ!
  refine Measure.ext_of_Ioc μ unifAngleMeasure fun a b hab => ?_
  -- Intersect with Ico 0 (2π) (both measures vanish outside)
  have hμ_inter : μ (Set.Ioc a b) = μ (Set.Ioc (max a 0) (min b (2 * Real.pi))) := by
    -- Differ only on a subset of (Ico 0 (2π))ᶜ ∪ {0, 2π}
    have hdiff1 : Set.Ioc a b \ Set.Ioc (max a 0) (min b (2 * Real.pi)) ⊆
        (Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ ∪ {0} ∪ {2 * Real.pi} := by
      intro x ⟨⟨hx1, hx2⟩, hnot⟩
      by_cases hx0 : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
      · by_cases h0 : x = 0
        · exact Or.inl (Or.inr h0)
        · exfalso; apply hnot
          refine ⟨max_lt hx1 (lt_of_le_of_ne hx0.1 (Ne.symm h0)), le_min hx2 (le_of_lt hx0.2)⟩
      · exact Or.inl (Or.inl hx0)
    have hdiff2 : Set.Ioc (max a 0) (min b (2 * Real.pi)) \ Set.Ioc a b ⊆ ∅ := by
      intro x ⟨⟨hx1, hx2⟩, hnot⟩
      exact hnot ⟨lt_of_le_of_lt (le_max_left a 0) hx1, le_trans hx2 (min_le_left b _)⟩
    have hnull1 : μ (Set.Ioc a b \ Set.Ioc (max a 0) (min b (2 * Real.pi))) = 0 := by
      have h0 : μ ((Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ ∪ {0} ∪ {2 * Real.pi}) = 0 := by
        apply le_antisymm _ zero_le
        calc μ ((Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ ∪ {0} ∪ {2 * Real.pi})
            ≤ μ ((Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ ∪ {0}) + μ {2 * Real.pi} := measure_union_le _ _
          _ ≤ μ (Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ + μ {0} + μ {2 * Real.pi} :=
              add_le_add (measure_union_le _ _) le_rfl
          _ = 0 := by rw [hsupp, hatom0, hatom0, add_zero, add_zero]
      exact measure_mono_null hdiff1 h0
    have hnull2 : μ (Set.Ioc (max a 0) (min b (2 * Real.pi)) \ Set.Ioc a b) = 0 :=
      measure_mono_null hdiff2 (by simp)
    apply le_antisymm
    · calc μ (Set.Ioc a b) ≤ μ (Set.Ioc (max a 0) (min b (2 * Real.pi)) ∪
            (Set.Ioc a b \ Set.Ioc (max a 0) (min b (2 * Real.pi)))) :=
          measure_mono fun x hx => by by_cases h : x ∈ Set.Ioc (max a 0) (min b (2 * Real.pi)); exact Or.inl h; exact Or.inr ⟨hx, h⟩
        _ ≤ μ (Set.Ioc (max a 0) (min b (2 * Real.pi))) + μ (Set.Ioc a b \ Set.Ioc (max a 0) (min b (2 * Real.pi))) :=
            measure_union_le _ _
        _ = μ (Set.Ioc (max a 0) (min b (2 * Real.pi))) := by rw [hnull1, add_zero]
    · calc μ (Set.Ioc (max a 0) (min b (2 * Real.pi)))
          ≤ μ (Set.Ioc a b ∪ (Set.Ioc (max a 0) (min b (2 * Real.pi)) \ Set.Ioc a b)) :=
            measure_mono fun x hx => by by_cases h : x ∈ Set.Ioc a b; exact Or.inl h; exact Or.inr ⟨hx, h⟩
        _ ≤ μ (Set.Ioc a b) + μ (Set.Ioc (max a 0) (min b (2 * Real.pi)) \ Set.Ioc a b) := measure_union_le _ _
        _ = μ (Set.Ioc a b) := by rw [hnull2, add_zero]
  set a' := max a 0 with ha'_def
  set b' := min b (2 * Real.pi) with hb'_def
  have hu_eq : unifAngleMeasure (Set.Ioc a b) = ENNReal.ofReal (max 0 (b' - a') / (2 * Real.pi)) := by
    unfold unifAngleMeasure
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc, smul_eq_mul]
    -- Ioc a b ∩ Ico 0 (2π) has same volume as Ioc a' b'
    have hvol : volume (Set.Ioc a b ∩ Set.Ico (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (max 0 (b' - a')) := by
      rcases le_or_gt b' a' with hle | hlt
      · rw [max_eq_left (by linarith), ENNReal.ofReal_zero]
        apply le_antisymm _ zero_le
        have hsub2 : Set.Ioc a b ∩ Set.Ico (0 : ℝ) (2 * Real.pi) ⊆ Set.Icc a' b' :=
          fun x ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨max_le (le_of_lt h1) h3, le_min h2 (le_of_lt h4)⟩
        calc volume (Set.Ioc a b ∩ Set.Ico (0 : ℝ) (2 * Real.pi)) ≤ volume (Set.Icc a' b') :=
              measure_mono hsub2
          _ = 0 := by rw [Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr (by linarith)]
      · have hsub1 : Set.Ioo a' b' ⊆ Set.Ioc a b ∩ Set.Ico (0 : ℝ) (2 * Real.pi) := fun x ⟨h1, h2⟩ =>
          ⟨⟨lt_of_le_of_lt (le_max_left a 0) h1, le_trans (le_of_lt h2) (min_le_left b _)⟩,
           ⟨le_trans (le_max_right a 0) (le_of_lt h1), lt_of_lt_of_le h2 (min_le_right b _)⟩⟩
        have hsub2 : Set.Ioc a b ∩ Set.Ico (0 : ℝ) (2 * Real.pi) ⊆ Set.Icc a' b' := fun x ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ =>
          ⟨max_le (le_of_lt h1) h3, le_min h2 (le_of_lt h4)⟩
        have heq1 : volume (Set.Ioo a' b') = ENNReal.ofReal (b' - a') := Real.volume_Ioo
        have heq2 : volume (Set.Icc a' b') = ENNReal.ofReal (b' - a') := Real.volume_Icc
        rw [max_eq_right (by linarith)]
        exact le_antisymm (heq2 ▸ measure_mono hsub2) (heq1 ▸ measure_mono hsub1)
    rw [hvol, ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  rw [hμ_inter, hu_eq]
  rcases le_or_gt b' a' with hle | hlt
  · rw [Set.Ioc_eq_empty (not_lt.mpr hle), measure_empty, max_eq_left (by linarith), zero_div, ENNReal.ofReal_zero]
  · rw [max_eq_right (by linarith)]
    -- Split [a', b'] at midpoint m' = (a' + b') / 2 so each half has length ≤ π!
    set m' := (a' + b') / 2 with hm'_def
    have hsplit : Set.Ioc a' b' = Set.Ioc a' m' ∪ Set.Ioc m' b' :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith [hm'_def]) (by linarith [hm'_def])).symm
    have hdisj : Disjoint (Set.Ioc a' m') (Set.Ioc m' b') := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have ha'0 : 0 ≤ a' := le_max_right a 0
    have hb'2 : b' ≤ 2 * Real.pi := min_le_right b (2 * Real.pi)
    have h1 := hIoc_short a' m' ha'0 (by linarith [hm'_def]) (by linarith [hm'_def])
      (by linarith [hm'_def])
    have h2 := hIoc_short m' b' (by linarith [hm'_def]) (by linarith [hm'_def]) hb'2
      (by linarith [hm'_def])
    have htot : (μ (Set.Ioc a' b')).toReal = (b' - a') / (2 * Real.pi) := by
      rw [hsplit, measure_union hdisj measurableSet_Ioc,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1, h2]
      rw [hm'_def]; ring
    rw [← htot, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- If a probability measure `ν` supported on `C_r` (`r > 0`) has angular pushforward
`unifAngleMeasure`, then `ν = uniformCircleMeasure r`. -/
lemma eq_uniformCircleMeasure_of_map_ang0 {r : ℝ} (hr : 0 < r) (ν : Measure ℝ²)
    [IsProbabilityMeasure ν] (hsupp : ν (circleSet r)ᶜ = 0)
    (hmap : ν.map ang0 = unifAngleMeasure) :
    ν = uniformCircleMeasure r := by
  unfold uniformCircleMeasure
  rw [← hmap, Measure.map_map (continuous_circleParam r).measurable measurable_ang0]
  have hae : (circleParam r ∘ ang0) =ᵐ[ν] id := by
    have hcr : ∀ᵐ x ∂ν, x ∈ circleSet r := by rw [ae_iff]; exact hsupp
    filter_upwards [hcr] with x hx
    exact circleParam_ang0 hr hx
  rw [Measure.map_congr hae, Measure.map_id]

/-- Infinite limiting support with equal closed-ball masses, diameter 1, and barycenter 0
must equal `(C_{1/2}, σ_{1/2})`. -/
lemma limit_is_circle_of_infinite {K : Set ℝ²} {ν : Measure ℝ²} [IsProbabilityMeasure ν]
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_diam : Metric.diam K = 1)
    (hν_supp : ν Kᶜ = 0) (hν_bary : ∫ z, z ∂ν = 0)
    (heq_ball : ∀ p ∈ K, ∀ q ∈ K, ∀ r ≥ 0,
      (ν (Metric.closedBall p r)).toReal = (ν (Metric.closedBall q r)).toReal)
    (hK_inf : K.Infinite) :
    K = circleSet (1 / 2) ∧ ν = uniformCircleMeasure (1 / 2) := by
  -- Step 1: Every p ∈ K has positive mass in every open ball (so K = supp ν)
  have hK_min : ∀ p ∈ K, ∀ r > 0, 0 < ν (Metric.ball p r) := by
    -- First show there exists SOME p₀ ∈ K with ∀ r > 0, 0 < ν (ball p₀ r)
    have hex_p0 : ∃ p₀ ∈ K, ∀ r > 0, 0 < ν (Metric.ball p₀ r) := by
      by_contra hnot
      push Not at hnot
      choose r hr_pos hr0 using hnot
      -- Cleaner: pick r : ℝ² → ℝ via Classical.choice
      have hex_r : ∀ p ∈ K, ∃ ρ > 0, ν (Metric.ball p ρ) = 0 := fun p hp =>
        ⟨r p hp, hr_pos p hp, le_antisymm (hr0 p hp) zero_le⟩
      choose ρ hρ using hex_r
      -- Cover K by open balls ball p (ρ p hp)
      have hcov' : K ⊆ ⋃ p : K, Metric.ball p.1 (ρ p.1 p.2) := fun p hp =>
        Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hρ p hp).1⟩
      obtain ⟨F, hFcov⟩ := hK_comp.elim_finite_subcover (fun p : K => Metric.ball p.1 (ρ p.1 p.2))
        (fun _ => Metric.isOpen_ball) hcov'
      have hνK0 : ν K = 0 := by
        apply le_antisymm _ zero_le
        calc ν K ≤ ν (⋃ p ∈ F, Metric.ball p.1 (ρ p.1 p.2)) := measure_mono hFcov
          _ ≤ ∑ p ∈ F, ν (Metric.ball p.1 (ρ p.1 p.2)) := measure_biUnion_finset_le F _
          _ = ∑ _p ∈ F, 0 := Finset.sum_congr rfl fun p _ => (hρ p.1 p.2).2
          _ = 0 := by simp
      have h1 : ν K = 1 := by
        have := measure_add_measure_compl (μ := ν) hK_comp.isClosed.measurableSet
        rw [hν_supp, add_zero, measure_univ] at this; exact this
      rw [h1] at hνK0; exact one_ne_zero hνK0
    obtain ⟨p₀, hp₀K, hp₀_pos⟩ := hex_p0
    intro p hpK r hr
    have hpos_cb : 0 < (ν (Metric.closedBall p₀ (r / 2))).toReal := by
      have hpos_m : 0 < ν (Metric.closedBall p₀ (r / 2)) :=
        lt_of_lt_of_le (hp₀_pos (r / 2) (by positivity)) (measure_mono Metric.ball_subset_closedBall)
      exact ENNReal.toReal_pos (ne_of_gt hpos_m) (measure_ne_top _ _)
    have heq := heq_ball p₀ hp₀K p hpK (r / 2) (by positivity)
    rw [heq] at hpos_cb
    have hpos_cb_p : 0 < ν (Metric.closedBall p (r / 2)) := by
      by_contra hle; push Not at hle
      have h0 : ν (Metric.closedBall p (r / 2)) = 0 := le_antisymm hle zero_le
      rw [h0] at hpos_cb; simp at hpos_cb
    exact lt_of_lt_of_le hpos_cb_p (measure_mono (Metric.closedBall_subset_ball (by linarith)))
  -- Step 2: M := NormalizedMeasure has diskDiscrep = 0, so Lemma 2.2 places K on circleSet R with R ≥ 1/2 > 0!
  let M : NormalizedMeasure :=
    { μ := ν
      hprob := inferInstance
      S := K
      hS_compact := hK_comp
      hS_ne := hK_ne
      hS_diam := hK_diam
      hS_supp := hν_supp
      hS_min := hK_min
      hbary := hν_bary }
  have hε0 : diskDiscrep M.μ M.S = 0 := by
    apply le_antisymm _ (diskDiscrep_nonneg M.μ M.hS_ne)
    apply csSup_le
    · obtain ⟨p, hp⟩ := hK_ne; exact ⟨0, p, hp, p, hp, 0, le_rfl, by simp⟩
    · rintro d ⟨p, hp, q, hq, r, hr, rfl⟩
      rw [heq_ball p hp q hq r hr, sub_self, abs_zero]
  obtain ⟨_, hR_low⟩ := lem_PTS_2_2 M
  obtain ⟨R, hR_def⟩ : ∃ R, R = Real.sqrt (∫ z, ‖z‖ ^ 2 ∂M.μ) := ⟨_, rfl⟩
  have hR_low' := hR_low (by rw [hε0]; norm_num)
  rw [← hR_def, hε0, mul_zero] at hR_low'
  have hR_pos : 0 < R := by linarith [hR_low'.1]
  have hK_on_circle : K ⊆ circleSet R := by
    intro p hp
    have h1 := (hR_low'.2 p hp).2
    have h2 : |‖p‖ - R| = 0 := le_antisymm h1 (abs_nonneg _)
    show ‖p‖ = R
    exact sub_eq_zero.mp (abs_eq_zero.mp h2)
  have hν_circle : ν (circleSet R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hK_on_circle) hν_supp
  -- Step 3: All atoms of ν vanish since K is infinite and ν({p}) is constant on K!
  have hatom0 : ∀ x : ℝ², ν {x} = 0 := by
    have hK_atom0 : ∀ p ∈ K, ν {p} = 0 := by
      intro p hp
      by_contra hne0
      set c := (ν {p}).toReal
      have hc_pos : 0 < c := ENNReal.toReal_pos hne0 (measure_ne_top _ _)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
      obtain ⟨F, hFK, hFcard⟩ := hK_inf.exists_subset_card_eq N
      have hsum : (ν (F : Set ℝ²)).toReal = (N : ℝ) * c := by
        have hbi : (F : Set ℝ²) = ⋃ q ∈ F, ({q} : Set ℝ²) := by ext x; simp
        rw [hbi, measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
          (fun _ _ => measurableSet_singleton _), ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
        have heq_c : ∀ q ∈ F, (ν {q}).toReal = c := fun q hq => by
          have := heq_ball q (hFK hq) p hp 0 le_rfl
          simpa [Metric.closedBall_zero] using this
        rw [Finset.sum_congr rfl heq_c, Finset.sum_const, nsmul_eq_mul, hFcard]
      have hle1 : (ν (F : Set ℝ²)).toReal ≤ 1 := by
        calc (ν (F : Set ℝ²)).toReal ≤ (ν Set.univ).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
          _ = 1 := by simp
      have hgt1 : 1 < (N : ℝ) * c := by
        have := (div_lt_iff₀ hc_pos).mp hN; linarith
      linarith
    intro x
    by_cases hx : x ∈ K
    · exact hK_atom0 x hx
    · exact measure_mono_null (Set.singleton_subset_iff.mpr hx) hν_supp
  -- Step 4: Pushforward λ = ν.map ang0 satisfies Lemma 2.5 with α = 0, δ = 0!
  let lam : Measure ℝ := ν.map ang0
  haveI : IsProbabilityMeasure lam :=
    ⟨by simp only [lam]; rw [Measure.map_apply measurable_ang0 MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hlam_supp0 : lam (Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ = 0 := by
    rw [Measure.map_apply measurable_ang0 measurableSet_Ico.compl]
    have hemp : ang0 ⁻¹' (Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ = ∅ := by
      ext x; simp [ang0_mem_Ico x]
    rw [hemp, measure_empty]
  let E : Set ℝ := {θ : ℝ | circleParam R θ ∈ K}
  have hE_cl : IsClosed E := hK_comp.isClosed.preimage (continuous_circleParam R)
  have hE_per : ∀ x, x ∈ E ↔ x + 2 * Real.pi ∈ E := by
    intro x
    simp only [E, Set.mem_ofPred_eq, circleParam]
    have hexp : Complex.exp (↑(x + 2 * Real.pi) * Complex.I) = Complex.exp (↑x * Complex.I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hlam_suppE : lam (Set.Ico (0 : ℝ) (2 * Real.pi) \ E) = 0 := by
    rw [Measure.map_apply measurable_ang0 (measurableSet_Ico.diff hE_cl.measurableSet)]
    apply measure_mono_null _ hν_supp
    intro x ⟨_, hxnotE⟩ hxK
    apply hxnotE
    show circleParam R (ang0 x) ∈ K
    rw [circleParam_ang0 hR_pos (hK_on_circle hxK)]
    exact hxK
  have hlam_atom0 : ∀ θ : ℝ, (lam {θ}).toReal ≤ 0 := by
    intro θ
    rw [Measure.map_apply measurable_ang0 (measurableSet_singleton θ)]
    by_cases hθ : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
    · have hsub : ang0 ⁻¹' {θ} ∩ circleSet R ⊆ {circleParam R θ} := by
        intro x ⟨hxθ, hxC⟩
        rw [Set.mem_singleton_iff]
        have hxang : ang0 x = θ := hxθ
        rw [← hxang, circleParam_ang0 hR_pos hxC]
      have h0 : ν (ang0 ⁻¹' {θ}) = 0 := by
        apply le_antisymm _ zero_le
        calc ν (ang0 ⁻¹' {θ}) ≤ ν ((ang0 ⁻¹' {θ} ∩ circleSet R) ∪ (circleSet R)ᶜ) :=
              measure_mono fun x hx => by by_cases hc : x ∈ circleSet R; exact Or.inl ⟨hx, hc⟩; exact Or.inr hc
          _ ≤ ν (ang0 ⁻¹' {θ} ∩ circleSet R) + ν (circleSet R)ᶜ := measure_union_le _ _
          _ ≤ ν {circleParam R θ} + 0 := add_le_add (measure_mono hsub) (le_of_eq hν_circle)
          _ = 0 := by rw [hatom0, add_zero]
      rw [h0]; simp
    · have hemp : ang0 ⁻¹' {θ} = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h; exact hθ (h ▸ ang0_mem_Ico x)
      rw [hemp, measure_empty]; simp
  -- For θ ∈ E and 0 ≤ t ≤ π/2, lam(circArc θ t) = ν(closedBall (circleParam R θ) (2 R sin (t/2)))!
  have hlam_arc_eq_ball : ∀ θ ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 →
      (lam (circArc θ t)).toReal = (ν (Metric.closedBall (circleParam R θ) (2 * R * Real.sin (t / 2)))).toReal := by
    intro θ _hθE t ht0 htpi2
    rw [Measure.map_apply measurable_ang0 (measurableSet_circArc θ t)]
    have hEq_on_C : ang0 ⁻¹' circArc θ t ∩ circleSet R = Metric.closedBall (circleParam R θ) (2 * R * Real.sin (t / 2)) ∩ circleSet R := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, circArc, Set.mem_ofPred_eq, Metric.mem_closedBall]
      constructor
      · rintro ⟨⟨_, hd⟩, hxC⟩
        refine ⟨?_, hxC⟩
        have hsin_eq : dist x (circleParam R θ) = 2 * R * |Real.sin (((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2)| := by
          conv_lhs => rw [← circleParam_ang0 hR_pos hxC]
          unfold circleParam
          rw [← dist_e2c, e2c_c2e, e2c_c2e, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hR_pos), norm_exp_sub_exp]
          ring
        rw [hsin_eq]
        have hsn_le : |Real.sin (((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2)| ≤ Real.sin (t / 2) := by
          have habs : |((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2| ≤ t / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right hd (by norm_num)
          have hsin_abs : |Real.sin (((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2)| =
              Real.sin (|((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2|) := by
            rcases le_or_gt 0 (((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2) with h | h
            · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.Angle.toReal_le_pi ((ang0 x : Real.Angle) - (θ : Real.Angle))]))]
            · rw [abs_of_neg h, Real.sin_neg, abs_of_neg (by
                have hpos : 0 < Real.sin (-(((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2)) :=
                  Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith [Real.Angle.neg_pi_lt_toReal ((ang0 x : Real.Angle) - (θ : Real.Angle))])
                rw [Real.sin_neg] at hpos; linarith)]
          rw [hsin_abs]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg (((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2), Real.pi_pos])
            (by linarith) habs
        nlinarith
      · rintro ⟨hball, hxC⟩
        refine ⟨⟨ang0_mem_Ico x, ?_⟩, hxC⟩
        have hsin_eq : dist x (circleParam R θ) = 2 * R * |Real.sin (((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2)| := by
          conv_lhs => rw [← circleParam_ang0 hR_pos hxC]
          unfold circleParam
          rw [← dist_e2c, e2c_c2e, e2c_c2e, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hR_pos), norm_exp_sub_exp]
          ring
        rw [hsin_eq] at hball
        have hsin_le : |Real.sin (((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2)| ≤ Real.sin (t / 2) := by
          nlinarith
        have hsin_abs : |Real.sin (((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2)| =
            Real.sin (distT (ang0 x : Real.Angle) (θ : Real.Angle) / 2) := by
          unfold distT
          have heq : |((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal| / 2 =
              |((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2| := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [heq]
          rcases le_or_gt 0 (((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2) with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.Angle.toReal_le_pi ((ang0 x : Real.Angle) - (θ : Real.Angle))]))]
          · rw [abs_of_neg h, Real.sin_neg, abs_of_neg (by
              have hpos : 0 < Real.sin (-(((ang0 x : Real.Angle) - (θ : Real.Angle)).toReal / 2)) :=
                Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith [Real.Angle.neg_pi_lt_toReal ((ang0 x : Real.Angle) - (θ : Real.Angle))])
              rw [Real.sin_neg] at hpos; linarith)]
        rw [hsin_abs] at hsin_le
        have hhalf_le : distT (ang0 x : Real.Angle) (θ : Real.Angle) / 2 ≤ t / 2 := by
          by_contra hgt; push Not at hgt
          have hlt := Real.strictMonoOn_sin
            ⟨by linarith [Real.pi_pos], by linarith⟩
            ⟨by linarith [distT_nonneg (ang0 x : Real.Angle) (θ : Real.Angle), Real.pi_pos],
             by linarith [distT_le_pi (ang0 x : Real.Angle) (θ : Real.Angle)]⟩ hgt
          linarith
        linarith
    have hmeas_C : ∀ S : Set ℝ², ν (S ∩ circleSet R) = ν S := fun S => by
      apply le_antisymm (measure_mono Set.inter_subset_left)
      calc ν S ≤ ν ((S ∩ circleSet R) ∪ (circleSet R)ᶜ) :=
            measure_mono fun x hx => by by_cases hc : x ∈ circleSet R; exact Or.inl ⟨hx, hc⟩; exact Or.inr hc
        _ ≤ ν (S ∩ circleSet R) + ν (circleSet R)ᶜ := measure_union_le _ _
        _ = ν (S ∩ circleSet R) := by rw [hν_circle, add_zero]
    rw [← hmeas_C (ang0 ⁻¹' circArc θ t), hEq_on_C, hmeas_C]
  have hcomp0 : ∀ θ ∈ E, ∀ φ ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 →
      |(lam (circArc θ t)).toReal - (lam (circArc φ t)).toReal| ≤ 0 := by
    intro θ hθE φ hφE t ht0 htpi2
    rw [hlam_arc_eq_ball θ hθE t ht0 htpi2, hlam_arc_eq_ball φ hφE t ht0 htpi2]
    have hr_nn : 0 ≤ 2 * R * Real.sin (t / 2) :=
      mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    rw [heq_ball (circleParam R θ) hθE (circleParam R φ) hφE _ hr_nn, sub_self, abs_zero]
  have harc_unif : ∀ θ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 → (lam (circArc θ t)).toReal = t / Real.pi := by
    intro θ t ht0 htpi2
    have h := lem_PTS_2_5 lam E hE_cl hE_per hlam_supp0 hlam_suppE le_rfl le_rfl hlam_atom0 hcomp0 θ t ht0 htpi2
    simp only [mul_zero, add_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  have hlam_eq : lam = unifAngleMeasure := eq_unifAngleMeasure_of_circArc lam hlam_supp0 harc_unif
  have hν_eq_R : ν = uniformCircleMeasure R := eq_uniformCircleMeasure_of_map_ang0 hR_pos ν hν_circle hlam_eq
  -- Step 5: Show K = circleSet R (since K is closed and every point of circleSet R has positive ν-ball mass!)
  have hK_eq_R : K = circleSet R := by
    apply Set.Subset.antisymm hK_on_circle
    intro x hxC
    by_contra hxnotK
    obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hK_comp.isClosed.isOpen_compl x hxnotK
    have hball0 : ν (Metric.ball x δ) = 0 := measure_mono_null hδball hν_supp
    -- Yet under uniformCircleMeasure R, ball x δ contains an arc around ang0 x of positive length!
    set t := min (Real.pi / 4) (δ / (2 * R))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have harc_sub : circArc (ang0 x) t ⊆ circleParam R ⁻¹' Metric.ball x δ := by
      intro θ ⟨_, hd⟩
      rw [Set.mem_preimage, Metric.mem_ball, ← circleParam_ang0 hR_pos hxC]
      unfold circleParam
      rw [← dist_e2c, e2c_c2e, e2c_c2e, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR_pos), norm_exp_sub_exp]
      have hsin_le : |Real.sin (((θ : Real.Angle) - (ang0 x : Real.Angle)).toReal / 2)| ≤ t / 2 := by
        calc |Real.sin (((θ : Real.Angle) - (ang0 x : Real.Angle)).toReal / 2)|
            ≤ |((θ : Real.Angle) - (ang0 x : Real.Angle)).toReal / 2| := Real.abs_sin_le_abs
          _ = distT (θ : Real.Angle) (ang0 x : Real.Angle) / 2 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; rfl
          _ ≤ t / 2 := div_le_div_of_nonneg_right hd (by norm_num)
      have h2Rt : 2 * R * (t / 2) = R * t := by ring
      have ht_le : t ≤ δ / (2 * R) := min_le_right _ _
      have hRt : R * t ≤ δ / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mp ht_le; linarith
      nlinarith
    have hpos : 0 < unifAngleMeasure (circArc (ang0 x) t) := by
      have heq : (unifAngleMeasure (circArc (ang0 x) t)).toReal = t / Real.pi := by
        rw [← hlam_eq]; exact harc_unif (ang0 x) t (le_of_lt ht_pos) (le_trans (min_le_left _ _) (by linarith [Real.pi_pos]))
      by_contra hle; push Not at hle
      have h0 : unifAngleMeasure (circArc (ang0 x) t) = 0 := le_antisymm hle zero_le
      rw [h0] at heq; simp at heq
      exact absurd heq.symm (ne_of_gt (div_pos ht_pos Real.pi_pos))
    have hball_pos : 0 < ν (Metric.ball x δ) := by
      rw [hν_eq_R, uniformCircleMeasure, Measure.map_apply (continuous_circleParam R).measurable Metric.isOpen_ball.measurableSet]
      exact lt_of_lt_of_le hpos (measure_mono harc_sub)
    rw [hball0] at hball_pos; exact lt_irrefl 0 hball_pos
  -- Step 6: diam (circleSet R) = 2 * R and diam K = 1 force R = 1 / 2!
  have hR_half : R = 1 / 2 := by
    have hdiam_R : Metric.diam (circleSet R) = 2 * R := by
      apply le_antisymm
      · refine Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq => ?_
        rw [dist_eq_norm]
        calc ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
          _ = R + R := by rw [hp, hq]
          _ = 2 * R := by ring
      · have h1 : circleParam R 0 ∈ circleSet R := norm_circleParam (le_of_lt hR_pos) 0
        have h2 : circleParam R Real.pi ∈ circleSet R := norm_circleParam (le_of_lt hR_pos) Real.pi
        have hbdd : Bornology.IsBounded (circleSet R) := by
          rw [← hK_eq_R]; exact hK_comp.isBounded
        have hd := Metric.dist_le_diam_of_mem hbdd h1 h2
        have hdist_eq : dist (circleParam R 0) (circleParam R Real.pi) = 2 * R := by
          unfold circleParam
          rw [← dist_e2c, e2c_c2e, e2c_c2e, dist_eq_norm, Complex.ofReal_zero, zero_mul,
            Complex.exp_zero, Complex.exp_pi_mul_I, mul_one, mul_neg_one, sub_neg_eq_add,
            ← two_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hR_pos)]
        linarith
    rw [hK_eq_R, hdiam_R] at hK_diam
    linarith
  subst hR_half
  exact ⟨hK_eq_R, hν_eq_R⟩

/-! ### Helper lemmas for Hausdorff/weak limits and finite-limit exclusion -/

/-- Hausdorff convergence preserves diameters of bounded sets. -/
lemma tendsto_diam_of_tendstoHausdorff {S : ℕ → Set ℝ²} {K : Set ℝ²}
    (hSbdd : ∀ j, Bornology.IsBounded (S j)) (hKbdd : Bornology.IsBounded K)
    (hH : TendstoHausdorff S K) :
    Tendsto (fun j => Metric.diam (S j)) atTop (nhds (Metric.diam K)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hH (ε / 3) (by positivity))
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨hSK, hKS⟩ := hN j hj
  have hle1 : Metric.diam (S j) ≤ Metric.diam K + 2 * (ε / 3) := by
    refine Metric.diam_le_of_forall_dist_le (by linarith [Metric.diam_nonneg (s := K)]) fun p₁ hp₁ p₂ hp₂ => ?_
    obtain ⟨q₁, hq₁, hd₁⟩ := hSK p₁ hp₁
    obtain ⟨q₂, hq₂, hd₂⟩ := hSK p₂ hp₂
    have hq12 : dist q₁ q₂ ≤ Metric.diam K := Metric.dist_le_diam_of_mem hKbdd hq₁ hq₂
    calc dist p₁ p₂ ≤ dist p₁ q₁ + dist q₁ p₂ := dist_triangle p₁ q₁ p₂
      _ ≤ dist p₁ q₁ + (dist q₁ q₂ + dist q₂ p₂) := by linarith [dist_triangle q₁ q₂ p₂]
      _ = dist p₁ q₁ + dist q₁ q₂ + dist p₂ q₂ := by rw [dist_comm q₂ p₂]; ring
      _ ≤ Metric.diam K + 2 * (ε / 3) := by linarith
  have hle2 : Metric.diam K ≤ Metric.diam (S j) + 2 * (ε / 3) := by
    refine Metric.diam_le_of_forall_dist_le (by linarith [Metric.diam_nonneg (s := S j)]) fun q₁ hq₁ q₂ hq₂ => ?_
    obtain ⟨p₁, hp₁, hd₁⟩ := hKS q₁ hq₁
    obtain ⟨p₂, hp₂, hd₂⟩ := hKS q₂ hq₂
    have hp12 : dist p₁ p₂ ≤ Metric.diam (S j) := Metric.dist_le_diam_of_mem (hSbdd j) hp₁ hp₂
    calc dist q₁ q₂ ≤ dist q₁ p₁ + dist p₁ q₂ := dist_triangle q₁ p₁ q₂
      _ ≤ dist q₁ p₁ + (dist p₁ p₂ + dist p₂ q₂) := by linarith [dist_triangle p₁ p₂ q₂]
      _ = dist q₁ p₁ + dist p₁ p₂ + dist q₂ p₂ := by rw [dist_comm p₂ q₂]; ring
      _ ≤ Metric.diam (S j) + 2 * (ε / 3) := by linarith [dist_comm q₁ p₁, dist_comm q₂ p₂]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Weak limit of measures supported on `S j` (with `S j → K` in Hausdorff distance) is supported on `K`. -/
lemma supp_subset_of_tendstoHausdorff {S : ℕ → Set ℝ²} {μ : ℕ → Measure ℝ²}
    (hprob : ∀ j, IsProbabilityMeasure (μ j))
    (hSsupp : ∀ j, μ j (S j)ᶜ = 0)
    {K : Set ℝ²} (hK_cl : IsClosed K)
    {ν : Measure ℝ²} [IsProbabilityMeasure ν]
    (hH : TendstoHausdorff S K)
    (hW : Tendsto (β := ProbabilityMeasure ℝ²) (fun j => (⟨μ j, hprob j⟩ : ProbabilityMeasure ℝ²)) atTop (nhds (⟨ν, by assumption⟩ : ProbabilityMeasure ℝ²))) :
    ν Kᶜ = 0 := by
  -- For every x ∉ K, pick open ball around x disjoint from a δ-neighborhood of K
  have hball0 : ∀ x ∈ Kᶜ, ∃ r > 0, ν (Metric.ball x r) = 0 := by
    intro x hx
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hK_cl.isOpen_compl x hx
    refine ⟨δ / 2, by positivity, ?_⟩
    -- Eventually S j ⊆ {p | ∃ q ∈ K, dist p q < δ/2}, which is disjoint from ball x (δ/2)!
    have hev0 : ∀ᶠ j in atTop, μ j (Metric.ball x (δ / 2)) = 0 := by
      refine (hH (δ / 2) (by positivity)).mono fun j ⟨hSK, _⟩ => ?_
      refine measure_mono_null ?_ (hSsupp j)
      intro y hy hyS
      obtain ⟨q, hqK, hyq⟩ := hSK y hyS
      have hxq : dist x q < δ := calc dist x q ≤ dist x y + dist y q := dist_triangle x y q
        _ < δ / 2 + δ / 2 := add_lt_add (by simpa [Metric.mem_ball, dist_comm] using hy) hyq
        _ = δ := by ring
      exact hδsub (Metric.mem_ball.mpr (by rw [dist_comm]; exact hxq)) hqK
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hW
      (Metric.isOpen_ball (x := x) (ε := δ / 2))
    have hlim0 : Filter.liminf (fun j => ((⟨μ j, hprob j⟩ : ProbabilityMeasure ℝ²) : Measure ℝ²)
        (Metric.ball x (δ / 2))) atTop ≤ 0 := by
      calc _ ≤ Filter.liminf (fun _ : ℕ => (0 : ENNReal)) atTop :=
            Filter.liminf_le_liminf (hev0.mono fun j hj => le_of_eq hj)
        _ = 0 := Filter.liminf_const 0
    exact le_antisymm (hle.trans hlim0) zero_le
  -- ℝ² is second-countable (Lindelöf), so Kᶜ is covered by countably many of these null balls!
  -- Cleaner: use TopologicalSpace.isOpen_iUnion_countable on the subtype Kᶜ
  let U : ↥(Kᶜ) → Set ℝ² := fun x => Metric.ball x.1 (hball0 x.1 x.2).choose
  obtain ⟨T, hTcnt, hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun _ => Metric.isOpen_ball)
  have hKsub : Kᶜ ⊆ ⋃ x ∈ T, U x := by
    intro y hy
    have : y ∈ ⋃ x : ↥(Kᶜ), U x := Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hball0 y hy).choose_spec.1⟩
    rwa [← hTcov] at this
  refine measure_mono_null hKsub ?_
  exact measure_biUnion_null_iff hTcnt |>.mpr fun x _ => (hball0 x.1 x.2).choose_spec.2

/-- Weak convergence of probability measures supported on `B̄(0, 1)` preserves barycenter `0`. -/
lemma barycenter_eq_zero_of_weak_limit {μ : ℕ → Measure ℝ²}
    (hprob : ∀ j, IsProbabilityMeasure (μ j))
    (hsupp : ∀ j, μ j (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0)
    (hbary : ∀ j, ∫ z, z ∂(μ j) = 0)
    {ν : Measure ℝ²} [IsProbabilityMeasure ν]
    (hν_supp : ν (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0)
    (hW : Tendsto (β := ProbabilityMeasure ℝ²) (fun j => (⟨μ j, hprob j⟩ : ProbabilityMeasure ℝ²)) atTop (nhds (⟨ν, by assumption⟩ : ProbabilityMeasure ℝ²))) :
    ∫ z, z ∂ν = 0 := by
  -- Test against bounded continuous clamped coordinate functions `z ↦ max (-1) (min 1 (z i))`
  have hcoord : ∀ i : Fin 2, ∫ z, z i ∂ν = 0 := by
    intro i
    let fi : BoundedContinuousFunction ℝ² ℝ :=
      ⟨⟨fun z => max (-1 : ℝ) (min 1 (z i)),
        continuous_const.max (continuous_const.min ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)))⟩,
       2, fun z₁ z₂ => by
        rw [Real.dist_eq, abs_le]
        have h1 : -1 ≤ max (-1 : ℝ) (min 1 (z₁ i)) := le_max_left _ _
        have h2 : max (-1 : ℝ) (min 1 (z₁ i)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
        have h3 : -1 ≤ max (-1 : ℝ) (min 1 (z₂ i)) := le_max_left _ _
        have h4 : max (-1 : ℝ) (min 1 (z₂ i)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
        constructor <;> linarith⟩
    have hclamp_eq : ∀ z ∈ Metric.closedBall (0 : ℝ²) 1, fi z = z i := by
      intro z hz
      have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hzi : |z i| ≤ 1 := le_trans (PiLp.norm_apply_le z i) hzn
      rw [abs_le] at hzi
      show max (-1 : ℝ) (min 1 (z i)) = z i
      rw [min_eq_right hzi.2, max_eq_right hzi.1]
    have hlim : Tendsto (fun j => ∫ z, fi z ∂(μ j)) atTop (nhds (∫ z, fi z ∂ν)) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hW) fi
    have hμ0 : ∀ j, ∫ z, fi z ∂(μ j) = 0 := by
      intro j
      haveI := hprob j
      have hae : (fun z => fi z) =ᵐ[μ j] fun z => z i := by
        have hball : ∀ᵐ z ∂(μ j), z ∈ Metric.closedBall (0 : ℝ²) 1 := by rw [ae_iff]; exact hsupp j
        filter_upwards [hball] with z hz using hclamp_eq z hz
      rw [integral_congr_ae hae]
      have hint_id : Integrable (fun z : ℝ² => z) (μ j) := by
        refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
        have hball : ∀ᵐ z ∂(μ j), z ∈ Metric.closedBall (0 : ℝ²) 1 := by rw [ae_iff]; exact hsupp j
        filter_upwards [hball] with z hz
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      let proj : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
      have hproj := proj.integral_comp_comm hint_id
      rw [hbary j, map_zero] at hproj
      exact hproj
    have hν_eq : ∫ z, fi z ∂ν = ∫ z, z i ∂ν := by
      apply integral_congr_ae
      have hball : ∀ᵐ z ∂ν, z ∈ Metric.closedBall (0 : ℝ²) 1 := by rw [ae_iff]; exact hν_supp
      filter_upwards [hball] with z hz using hclamp_eq z hz
    rw [hν_eq] at hlim
    simp only [hμ0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hint_ν : Integrable (fun z : ℝ² => z) ν := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
    have hball : ∀ᵐ z ∂ν, z ∈ Metric.closedBall (0 : ℝ²) 1 := by rw [ae_iff]; exact hν_supp
    filter_upwards [hball] with z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  ext i
  let proj : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
  have hproj := proj.integral_comp_comm hint_ν
  simpa [proj, hcoord i] using hproj.symm

/-- In `ℝ²`, a vector orthogonal to two nonzero orthogonal vectors must be `0`. -/
lemma eq_zero_of_orthogonal_basis_R2 {a z e : ℝ²} (ha : a ≠ 0) (hz : z ≠ 0)
    (haz : inner ℝ a z = 0) (hea : inner ℝ e a = 0) (hez : inner ℝ e z = 0) : e = 0 := by
  have hia : a 0 * e 0 + a 1 * e 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hea
    simp at hea; linarith
  have hiz : z 0 * e 0 + z 1 * e 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hez
    simp at hez; linarith
  have hiaz : a 0 * z 0 + a 1 * z 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at haz
    simp at haz; linarith
  have hdet_sq : (a 0 * z 1 - a 1 * z 0) ^ 2 = (a 0 ^ 2 + a 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by
    linear_combination (-(a 0 * z 0 + a 1 * z 1)) * hiaz
  have ha_sq : 0 < a 0 ^ 2 + a 1 ^ 2 := by
    have hpos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
    rw [EuclideanSpace.norm_sq_eq] at hpos
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hpos
  have hz_sq : 0 < z 0 ^ 2 + z 1 ^ 2 := by
    have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    rw [EuclideanSpace.norm_sq_eq] at hpos
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hpos
  have hdet_ne : a 0 * z 1 - a 1 * z 0 ≠ 0 := by
    intro h0; rw [h0] at hdet_sq; nlinarith
  have he0 : e 0 = 0 := by
    have : (a 0 * z 1 - a 1 * z 0) * e 0 = 0 := by linear_combination z 1 * hia - a 1 * hiz
    exact (mul_eq_zero.mp this).resolve_left hdet_ne
  have he1 : e 1 = 0 := by
    have : (a 0 * z 1 - a 1 * z 0) * e 1 = 0 := by linear_combination a 0 * hiz - z 0 * hia
    exact (mul_eq_zero.mp this).resolve_left hdet_ne
  ext i; fin_cases i <;> simp [he0, he1]

/-- A subset `K ⊆ circleSet R ∩ {v | ⟪v, a⟫ = 0}` with `a ≠ 0` and `diam K = 1`
equals `{z, -z}` for a vector `z` with `‖z‖ = 1/2` and `⟪z, a⟫ = 0`. -/
lemma circle_inter_perp_eq_pair {K : Set ℝ²} {a : ℝ²} {R : ℝ} (ha : a ≠ 0) (hR : 0 ≤ R)
    (hK_circle : K ⊆ circleSet R) (hK_perp : ∀ v ∈ K, inner ℝ v a = 0)
    (hK_diam : Metric.diam K = 1) (hK_bdd : Bornology.IsBounded K) :
    ∃ z : ℝ², ‖z‖ = 1 / 2 ∧ inner ℝ z a = 0 ∧ K = {z, -z} := by
  -- Define unit vector u orthogonal to a: u = (‖a‖⁻¹) • c2e (I * e2c a)
  let u : ℝ² := (‖a‖⁻¹) • c2e (Complex.I * e2c a)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)), norm_c2e, norm_mul,
      Complex.norm_I, one_mul, norm_e2c, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hu_perp : inner ℝ u a = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [u, e2c, c2e]; ring
  -- Every v ∈ K satisfies v = ±(R • u)!
  have hK_sub : K ⊆ {R • u, -(R • u)} := by
    intro v hv
    have hvC : ‖v‖ = R := hK_circle hv
    have hv_perp : inner ℝ v a = 0 := hK_perp v hv
    -- Decompose v = c • u + d • a; since v ⊥ a and u ⊥ a, d = 0, so v = c • u with |c| = R!
    set c := inner ℝ v u
    have hveq : v = c • u := by
      have hdiff_a : inner ℝ (v - c • u) a = 0 := by
        rw [inner_sub_left, inner_smul_left, hv_perp, hu_perp]; simp
      have hdiff_u : inner ℝ (v - c • u) u = 0 := by
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]; simp [c]
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
      have hua : inner ℝ a u = 0 := by rw [real_inner_comm]; exact hu_perp
      exact sub_eq_zero.mp (eq_zero_of_orthogonal_basis_R2 ha hu_ne hua hdiff_a hdiff_u)
    have hc_abs : |c| = R := by
      have := congrArg norm hveq
      rw [hvC, norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at this
      exact this.symm
    rcases abs_eq hR |>.mp hc_abs with rfl | hneg
    · exact Or.inl hveq
    · right; rw [hveq, hneg, neg_smul]; exact Set.mem_singleton _
  -- Since diam K = 1, K must contain BOTH R • u and -(R • u), and 2 * R = 1!
  have h2R_eq : 2 * R = 1 := by
    have hle : Metric.diam K ≤ 2 * R := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
      rw [dist_eq_norm]
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ = R + R := by rw [hK_circle hx, hK_circle hy]
        _ = 2 * R := by ring
    have hge : 1 ≤ 2 * R := by linarith
    -- If K had ≤ 1 point, diam K = 0 ≠ 1!
    have hboth : R • u ∈ K ∧ -(R • u) ∈ K := by
      constructor
      · by_contra hnot
        have hsub1 : K ⊆ {-(R • u)} := fun v hv => (hK_sub hv).resolve_left (fun h => hnot (h ▸ hv))
        have hd0 : Metric.diam K ≤ 0 := Metric.diam_le_of_forall_dist_le le_rfl fun x hx y hy => by
          rw [Set.mem_singleton_iff.mp (hsub1 hx), Set.mem_singleton_iff.mp (hsub1 hy), dist_self]
        linarith
      · by_contra hnot
        have hsub1 : K ⊆ {R • u} := fun v hv => (hK_sub hv).resolve_right (fun h => hnot (h ▸ hv))
        have hd0 : Metric.diam K ≤ 0 := Metric.diam_le_of_forall_dist_le le_rfl fun x hx y hy => by
          rw [Set.mem_singleton_iff.mp (hsub1 hx), Set.mem_singleton_iff.mp (hsub1 hy), dist_self]
        linarith
    have hdist_both : dist (R • u) (-(R • u)) ≤ 1 := by
      rw [← hK_diam]; exact Metric.dist_le_diam_of_mem hK_bdd hboth.1 hboth.2
    have hdist_eq : dist (R • u) (-(R • u)) = 2 * R := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, smul_smul, norm_smul,
        Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
    linarith
  have hR_half : R = 1 / 2 := by linarith
  subst hR_half
  refine ⟨(1 / 2 : ℝ) • u, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu_norm, mul_one]
  · rw [inner_smul_left]; simp [hu_perp]
  · apply Set.Subset.antisymm hK_sub
    intro v hv
    rcases hv with rfl | rfl
    · by_contra hnot
      have hsub1 : K ⊆ {-((1 / 2 : ℝ) • u)} := fun w hw => (hK_sub hw).resolve_left (fun h => hnot (h ▸ hw))
      have hd0 : Metric.diam K ≤ 0 := Metric.diam_le_of_forall_dist_le le_rfl fun x hx y hy => by
        rw [Set.mem_singleton_iff.mp (hsub1 hx), Set.mem_singleton_iff.mp (hsub1 hy), dist_self]
      linarith
    · by_contra hnot
      have hsub1 : K ⊆ {(1 / 2 : ℝ) • u} := fun w hw => (hK_sub hw).resolve_right (fun h => hnot (h ▸ hw))
      have hd0 : Metric.diam K ≤ 0 := Metric.diam_le_of_forall_dist_le le_rfl fun x hx y hy => by
        rw [Set.mem_singleton_iff.mp (hsub1 hx), Set.mem_singleton_iff.mp (hsub1 hy), dist_self]
      linarith

/-- Barycenter of a positive-measure measurable subset of `B̄(a, r)` lies in `B̄(a, r)`. -/
lemma barycenter_dist_le {μ : Measure ℝ²} [IsFiniteMeasure μ] {T : Set ℝ²}
    (hT_meas : MeasurableSet T) (hT_pos : 0 < μ T) {a : ℝ²} {r : ℝ} (hr : 0 ≤ r)
    (hT_sub : T ⊆ Metric.closedBall a r) :
    dist (barycenter μ T) a ≤ r := by
  have hm_pos : 0 < (μ T).toReal := ENNReal.toReal_pos (ne_of_gt hT_pos) (measure_ne_top μ T)
  have hint : IntegrableOn (fun z : ℝ² => z) T μ := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable (‖a‖ + r) ?_
    have hae : ∀ᵐ z ∂(μ.restrict T), z ∈ T := ae_restrict_mem hT_meas
    filter_upwards [hae] with z hz
    have hza : ‖z - a‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hT_sub hz
    have hzeq : z = a + (z - a) := by abel
    calc ‖z‖ = ‖a + (z - a)‖ := congrArg norm hzeq
      _ ≤ ‖a‖ + ‖z - a‖ := norm_add_le _ _
      _ ≤ ‖a‖ + r := by linarith
  have hsub_eq : barycenter μ T - a = ((μ T).toReal)⁻¹ • ∫ z in T, (z - a) ∂μ := by
    unfold barycenter
    rw [integral_sub hint (integrableOn_const (measure_ne_top μ T)), setIntegral_const,
      Measure.real_def, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hm_pos), one_smul]
  rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hm_pos))]
  have hnorm_le : ‖∫ z in T, (z - a) ∂μ‖ ≤ r * (μ T).toReal := by
    calc ‖∫ z in T, (z - a) ∂μ‖
        ≤ ∫ z in T, ‖z - a‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _z in T, r ∂μ := by
          apply setIntegral_mono_on (hint.sub (integrableOn_const (measure_ne_top μ T))).norm
            (integrableOn_const (measure_ne_top μ T)) hT_meas
          intro z hz
          simpa [Metric.mem_closedBall, dist_eq_norm] using hT_sub hz
      _ = r * (μ T).toReal := by rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
  calc (μ T).toReal⁻¹ * ‖∫ z in T, (z - a) ∂μ‖
      ≤ (μ T).toReal⁻¹ * (r * (μ T).toReal) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (le_of_lt hm_pos))
    _ = r := by field_simp

/-- Two-sequence version of `eq_closedBall_measure_of_limit`: if `(S₁ j, μ₁ j) → (K₁, ν₁)`
and `(S₂ j, μ₂ j) → (K₂, ν₂)` on `B̄(0, 1)`, and the cross-discrepancy between closed-ball
masses at centers `p_j ∈ S₁ j` and `q_j ∈ S₂ j` tends to `0` uniformly in `r ≥ 0`, then
`(ν₁ (B̄(p, r))).toReal = (ν₂ (B̄(q, r))).toReal` for all `p ∈ K₁`, `q ∈ K₂`, `r ≥ 0`. -/
lemma eq_closedBall_measure_of_two_limits
    {S₁ S₂ : ℕ → Set ℝ²} {μ₁ μ₂ : ℕ → Measure ℝ²}
    (hprob₁ : ∀ j, IsProbabilityMeasure (μ₁ j))
    (hprob₂ : ∀ j, IsProbabilityMeasure (μ₂ j))
    (hsupp₁ : ∀ j, μ₁ j (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0)
    (hsupp₂ : ∀ j, μ₂ j (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0)
    {K₁ K₂ : Set ℝ²} {ν₁ ν₂ : Measure ℝ²}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁_supp : ν₁ (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0)
    (hν₂_supp : ν₂ (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0)
    (hH₁ : TendstoHausdorff S₁ K₁) (hH₂ : TendstoHausdorff S₂ K₂)
    (hW₁ : Tendsto (β := ProbabilityMeasure ℝ²) (fun j => (⟨μ₁ j, hprob₁ j⟩ : ProbabilityMeasure ℝ²)) atTop (nhds (⟨ν₁, by assumption⟩ : ProbabilityMeasure ℝ²)))
    (hW₂ : Tendsto (β := ProbabilityMeasure ℝ²) (fun j => (⟨μ₂ j, hprob₂ j⟩ : ProbabilityMeasure ℝ²)) atTop (nhds (⟨ν₂, by assumption⟩ : ProbabilityMeasure ℝ²)))
    {δ : ℕ → ℝ} (hδ_lim : Tendsto δ atTop (nhds 0))
    (hδ_bound : ∀ᶠ j in atTop, ∀ p ∈ S₁ j, ∀ q ∈ S₂ j, ∀ r ≥ 0,
      |(μ₁ j (Metric.closedBall p r)).toReal - (μ₂ j (Metric.closedBall q r)).toReal| ≤ δ j)
    {p q : ℝ²} (hp : p ∈ K₁) (hq : q ∈ K₂) {r : ℝ} (hr : 0 ≤ r) :
    (ν₁ (Metric.closedBall p r)).toReal = (ν₂ (Metric.closedBall q r)).toReal := by
  have hex_seq : ∀ (S : ℕ → Set ℝ²) (K : Set ℝ²), TendstoHausdorff S K →
      ∀ x ∈ K, ∃ xs : ℕ → ℝ², (∀ᶠ j in atTop, xs j ∈ S j) ∧ Tendsto xs atTop (nhds x) :=
    fun S K hH x hx => exists_seq_of_tendstoHausdorff hH hx
  obtain ⟨ps, hps_mem, hps_lim⟩ := hex_seq S₁ K₁ hH₁ p hp
  obtain ⟨qs, hqs_mem, hqs_lim⟩ := hex_seq S₂ K₂ hH₂ q hq
  -- Step 2: For every η > 0, ∫ rampFn r η (dist z p) dν₁ = ∫ rampFn r η (dist z q) dν₂
  have hramp_eq : ∀ η > 0,
      ∫ z, rampFn r η (dist z p) ∂ν₁ = ∫ z, rampFn r η (dist z q) ∂ν₂ := by
    intro η hη
    have hdiff_j : ∀ᶠ j in atTop,
        |∫ z, rampFn r η (dist z (ps j)) ∂(μ₁ j) -
         ∫ z, rampFn r η (dist z (qs j)) ∂(μ₂ j)| ≤ δ j := by
      filter_upwards [hps_mem, hqs_mem, hδ_bound] with j hpj hqj hbd
      haveI := hprob₁ j
      haveI := hprob₂ j
      have hfub : ∀ (μ : Measure ℝ²) [IsProbabilityMeasure μ] (c : ℝ²),
          ∫ z, rampFn r η (dist z c) ∂μ =
            η⁻¹ * ∫ s in Set.Icc r (r + η), (μ (Metric.closedBall c s)).toReal ∂volume := by
        intro μ _ c
        have hstep1 : ∫ z, rampFn r η (dist z c) ∂μ =
            ∫ z, (η⁻¹ * ∫ s in Set.Icc r (r + η), (Set.Iic s).indicator (fun _ => (1 : ℝ)) (dist z c) ∂volume) ∂μ := by
          congr 1; ext z; exact rampFn_eq_avg_indicator hη
        rw [hstep1, integral_const_mul]
        congr 1
        have hprod_int : Integrable (fun p : ℝ² × ℝ =>
            (Set.Iic p.2).indicator (fun _ => (1 : ℝ)) (dist p.1 c))
            (μ.prod (volume.restrict (Set.Icc r (r + η)))) := by
          haveI : IsFiniteMeasure (volume.restrict (Set.Icc r (r + η))) :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
          refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => ?_)
          · have hmeas_set : MeasurableSet {x : ℝ² × ℝ | dist x.1 c ≤ x.2} :=
              isClosed_le ((continuous_id.comp continuous_fst).dist continuous_const) continuous_snd |>.measurableSet
            have hfun_eq : (fun x : ℝ² × ℝ => (Set.Iic x.2).indicator (fun _ => (1 : ℝ)) (dist x.1 c)) =
                {x : ℝ² × ℝ | dist x.1 c ≤ x.2}.indicator (fun _ => (1 : ℝ)) := by
              ext x; simp [Set.indicator]
            rw [hfun_eq]
            exact (measurable_const.indicator hmeas_set).aestronglyMeasurable
          · by_cases h : dist x.1 c ≤ x.2 <;> simp [Set.indicator, h]
        rw [integral_integral_swap (f := fun z s => (Set.Iic s).indicator (fun _ => (1 : ℝ)) (dist z c))
          hprod_int]
        congr 1; ext s
        have hind_eq : (fun z : ℝ² => (Set.Iic s).indicator (fun _ => (1 : ℝ)) (dist z c)) =
            (Metric.closedBall c s).indicator (fun _ => (1 : ℝ)) := by
          ext z; simp [Set.indicator, Metric.mem_closedBall]
        rw [hind_eq, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet,
          Measure.real_def, smul_eq_mul, mul_one]
      rw [hfub (μ₁ j) (ps j), hfub (μ₂ j) (qs j), ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (le_of_lt hη))]
      have hint1 : IntegrableOn (fun s => (μ₁ j (Metric.closedBall (ps j) s)).toReal) (Set.Icc r (r + η)) volume := by
        have hmono : Monotone (fun s => (μ₁ j (Metric.closedBall (ps j) s)).toReal) := fun a b hab =>
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Metric.closedBall_subset_closedBall hab))
        exact Integrable.of_bound hmono.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun s => by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          have := ENNReal.toReal_mono (measure_ne_top (μ₁ j) _) (measure_mono (Set.subset_univ (Metric.closedBall (ps j) s)))
          simpa using this)
      have hint2 : IntegrableOn (fun s => (μ₂ j (Metric.closedBall (qs j) s)).toReal) (Set.Icc r (r + η)) volume := by
        have hmono : Monotone (fun s => (μ₂ j (Metric.closedBall (qs j) s)).toReal) := fun a b hab =>
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Metric.closedBall_subset_closedBall hab))
        exact Integrable.of_bound hmono.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun s => by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          have := ENNReal.toReal_mono (measure_ne_top (μ₂ j) _) (measure_mono (Set.subset_univ (Metric.closedBall (qs j) s)))
          simpa using this)
      rw [← integral_sub hint1 hint2]
      calc η⁻¹ * |∫ s in Set.Icc r (r + η), ((μ₁ j (Metric.closedBall (ps j) s)).toReal -
              (μ₂ j (Metric.closedBall (qs j) s)).toReal) ∂volume|
          ≤ η⁻¹ * ∫ s in Set.Icc r (r + η), |(μ₁ j (Metric.closedBall (ps j) s)).toReal -
              (μ₂ j (Metric.closedBall (qs j) s)).toReal| ∂volume := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hη))
            exact abs_integral_le_integral_abs
        _ ≤ η⁻¹ * ∫ _s in Set.Icc r (r + η), δ j ∂volume := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hη))
            apply setIntegral_mono_on (hint1.sub hint2).abs (integrableOn_const measure_Icc_lt_top.ne)
              measurableSet_Icc
            intro s hs
            exact hbd (ps j) hpj (qs j) hqj s (le_trans hr hs.1)
        _ = δ j := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            field_simp; ring
    have hconv : ∀ (μ : ℕ → Measure ℝ²) (hprob : ∀ j, IsProbabilityMeasure (μ j))
        {ν : Measure ℝ²} [IsProbabilityMeasure ν]
        (hW : Tendsto (β := ProbabilityMeasure ℝ²) (fun j => (⟨μ j, hprob j⟩ : ProbabilityMeasure ℝ²)) atTop (nhds (⟨ν, by assumption⟩ : ProbabilityMeasure ℝ²)))
        (cs : ℕ → ℝ²) (c : ℝ²), Tendsto cs atTop (nhds c) →
        Tendsto (fun j => ∫ z, rampFn r η (dist z (cs j)) ∂(μ j)) atTop
          (nhds (∫ z, rampFn r η (dist z c) ∂ν)) := by
      intro μ hprob ν _ hW cs c hcs
      let fc : BoundedContinuousFunction ℝ² ℝ :=
        ⟨⟨fun z => rampFn r η (dist z c),
          (rampFn_continuous r η).comp (continuous_id.dist continuous_const)⟩,
         1, fun z₁ z₂ => by
          rw [Real.dist_eq, abs_le]
          have h1 := rampFn_nonneg r η (dist z₁ c)
          have h2 := rampFn_le_one r η (dist z₁ c)
          have h3 := rampFn_nonneg r η (dist z₂ c)
          have h4 := rampFn_le_one r η (dist z₂ c)
          constructor <;> linarith⟩
      have hweak : Tendsto (fun j => ∫ z, fc z ∂(μ j)) atTop (nhds (∫ z, fc z ∂ν)) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hW) fc
      have hlip : ∀ j z, |rampFn r η (dist z (cs j)) - rampFn r η (dist z c)| ≤ dist (cs j) c / η := by
        intro j z
        have htri : |dist z (cs j) - dist z c| ≤ dist (cs j) c := by
          rw [dist_comm z (cs j), dist_comm z c]; exact abs_dist_sub_le (cs j) c z
        have hramplip : ∀ t₁ t₂ : ℝ, |rampFn r η t₁ - rampFn r η t₂| ≤ |t₁ - t₂| / η :=
          rampFn_lipschitz hη
        exact le_trans (hramplip _ _) (div_le_div_of_nonneg_right htri (le_of_lt hη))
      have hclose : Tendsto (fun j => ∫ z, rampFn r η (dist z (cs j)) ∂(μ j) -
          ∫ z, rampFn r η (dist z c) ∂(μ j)) atTop (nhds 0) := by
        refine squeeze_zero_norm (a := fun j => dist (cs j) c / η) (fun j => ?_) ?_
        · haveI := hprob j
          have hint1 : Integrable (fun z => rampFn r η (dist z (cs j))) (μ j) :=
            Integrable.of_bound ((rampFn_continuous r η).comp (continuous_id.dist continuous_const)).aestronglyMeasurable
              1 (Eventually.of_forall fun z => by
                rw [Real.norm_of_nonneg (rampFn_nonneg _ _ _)]; exact rampFn_le_one _ _ _)
          have hint2 : Integrable (fun z => rampFn r η (dist z c)) (μ j) :=
            Integrable.of_bound ((rampFn_continuous r η).comp (continuous_id.dist continuous_const)).aestronglyMeasurable
              1 (Eventually.of_forall fun z => by
                rw [Real.norm_of_nonneg (rampFn_nonneg _ _ _)]; exact rampFn_le_one _ _ _)
          rw [Real.norm_eq_abs, ← integral_sub hint1 hint2]
          calc |∫ z, (rampFn r η (dist z (cs j)) - rampFn r η (dist z c)) ∂(μ j)|
              ≤ ∫ z, |rampFn r η (dist z (cs j)) - rampFn r η (dist z c)| ∂(μ j) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _z, dist (cs j) c / η ∂(μ j) :=
                integral_mono (hint1.sub hint2).abs (integrable_const _) (hlip j)
            _ = dist (cs j) c / η := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        · have h0 : Tendsto (fun j => dist (cs j) c) atTop (nhds 0) :=
            tendsto_iff_dist_tendsto_zero.mp hcs
          simpa using h0.div_const η
      have hsum := hclose.add hweak
      simpa [fc] using hsum
    have hlim_diff := ((hconv μ₁ hprob₁ hW₁ ps p hps_lim).sub (hconv μ₂ hprob₂ hW₂ qs q hqs_lim)).abs
    have hle0 : |∫ z, rampFn r η (dist z p) ∂ν₁ - ∫ z, rampFn r η (dist z q) ∂ν₂| ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_diff hδ_lim hdiff_j
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  -- Step 3: Let η = 1/(k+1) ↓ 0 via DCT
  have hdct : ∀ (ν : Measure ℝ²) [IsProbabilityMeasure ν] (c : ℝ²),
      Tendsto (fun k : ℕ => ∫ z, rampFn r (1 / ((k : ℝ) + 1)) (dist z c) ∂ν) atTop
        (nhds (ν (Metric.closedBall c r)).toReal) := by
    intro ν _ c
    have hlim_ind : (ν (Metric.closedBall c r)).toReal =
        ∫ z, (Metric.closedBall c r).indicator (fun _ => (1 : ℝ)) z ∂ν := by
      rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet,
        Measure.real_def, smul_eq_mul, mul_one]
    rw [hlim_ind]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => ((rampFn_continuous r (1 / ((k : ℝ) + 1))).comp (continuous_id.dist continuous_const)).aestronglyMeasurable)
      (integrable_const 1)
      (fun k => Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (rampFn_nonneg _ _ _)]; exact rampFn_le_one _ _ _)
      (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Metric.closedBall c r
    · simp only [Set.indicator_of_mem hz]
      have hdist : dist z c ≤ r := Metric.mem_closedBall.mp hz
      have hconst : ∀ k : ℕ, rampFn r (1 / ((k : ℝ) + 1)) (dist z c) = 1 :=
        fun k => rampFn_eq_one_of_le (by positivity) hdist
      simp only [hconst]; exact tendsto_const_nhds
    · simp only [Set.indicator_of_notMem hz]
      have hgt : r < dist z c := not_le.mp (by simpa [Metric.mem_closedBall] using hz)
      obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      refine tendsto_atTop_of_eventually_const (i₀ := K0) fun k hk => ?_
      apply rampFn_eq_zero_of_ge (by positivity)
      have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K0 : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      linarith
  have h1 := hdct ν₁ p
  have h2 := hdct ν₂ q
  have heq_seq : (fun k : ℕ => ∫ z, rampFn r (1 / ((k : ℝ) + 1)) (dist z p) ∂ν₁) =
      (fun k : ℕ => ∫ z, rampFn r (1 / ((k : ℝ) + 1)) (dist z q) ∂ν₂) := by
    ext k; exact hramp_eq (1 / ((k : ℝ) + 1)) (by positivity)
  rw [heq_seq] at h1
  exact tendsto_nhds_unique h1 h2

/-- If a probability measure `ν` supported on a compact set `K` has barycenter `0` and
equal closed-ball masses at all centers in `K`, then `‖p‖` is constant on `K`. -/
lemma norm_const_of_eq_closedBall {K : Set ℝ²} {ν : Measure ℝ²} [IsProbabilityMeasure ν]
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hν_supp : ν Kᶜ = 0)
    (hν_bary : ∫ z, z ∂ν = 0)
    (heq_ball : ∀ p ∈ K, ∀ q ∈ K, ∀ r ≥ 0,
      (ν (Metric.closedBall p r)).toReal = (ν (Metric.closedBall q r)).toReal) :
    ∃ R ≥ 0, ∀ p ∈ K, ‖p‖ = R := by
  obtain ⟨p₀, hp₀⟩ := hK_ne
  refine ⟨‖p₀‖, norm_nonneg p₀, fun p hp => ?_⟩
  obtain ⟨M, hM⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ²)
  have hM_nn : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right _ _)
  set B : ℝ := max M 1
  have hK_B : ∀ z ∈ K, ‖z‖ ≤ B := fun z hz => by
    have := Metric.mem_closedBall.mp (hM hz)
    rw [dist_zero_right] at this
    exact le_trans this (le_max_left _ _)
  have hint_id : Integrable (fun z : ℝ² => z) ν := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable B ?_
    have hae : ∀ᵐ z ∂ν, z ∈ K := by rw [ae_iff]; exact hν_supp
    filter_upwards [hae] with z hz using hK_B z hz
  have hint_sq : Integrable (fun z : ℝ² => ‖z‖ ^ 2) ν := by
    refine Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable (B ^ 2) ?_
    have hae : ∀ᵐ z ∂ν, z ∈ K := by rw [ae_iff]; exact hν_supp
    filter_upwards [hae] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg z) (hK_B z hz) 2
  have hsecond : ∀ x ∈ K, ∫ z, ‖x - z‖ ^ 2 ∂ν = ‖x‖ ^ 2 + ∫ z, ‖z‖ ^ 2 ∂ν := by
    intro x _
    have hexp : ∀ z : ℝ², ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x z + ‖z‖ ^ 2 := fun z => by
      rw [norm_sub_sq_real]
    simp_rw [hexp]
    have hint_in : Integrable (fun z : ℝ² => 2 * inner ℝ x z) ν :=
      ((innerSL ℝ x).integrable_comp hint_id).const_mul 2
    have hint1 : Integrable (fun z : ℝ² => ‖x‖ ^ 2 - 2 * inner ℝ x z) ν :=
      (integrable_const _).sub hint_in
    rw [integral_add hint1 hint_sq,
      integral_sub (integrable_const _) hint_in, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul]
    have hin0 : ∫ z, inner ℝ x z ∂ν = 0 := by
      have := (innerSL ℝ x).integral_comp_comm hint_id
      rw [hν_bary, map_zero] at this
      exact this
    rw [hin0]; ring
  -- Layer-cake: ∫ ‖x - z‖² dν = ∫_0^(4B²) (1 - ν(closedBall x √t)) dt
  have hlayer : ∀ x ∈ K, ∫ z, ‖x - z‖ ^ 2 ∂ν =
      ∫ t in Set.Ioc (0 : ℝ) (4 * B ^ 2), (1 - (ν (Metric.closedBall x (Real.sqrt t))).toReal) ∂volume := by
    intro x hx
    have hdist_le : ∀ z ∈ K, ‖x - z‖ ^ 2 ≤ 4 * B ^ 2 := fun z hz => by
      have htri : ‖x - z‖ ≤ 2 * B := by
        calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
          _ ≤ B + B := add_le_add (hK_B x hx) (hK_B z hz)
          _ = 2 * B := by ring
      nlinarith [norm_nonneg (x - z)]
    have hstep : ∀ z ∈ K, ‖x - z‖ ^ 2 =
        ∫ t in Set.Ioc (0 : ℝ) (4 * B ^ 2),
          (if Real.sqrt t < ‖x - z‖ then (1 : ℝ) else 0) ∂volume := by
      intro z hz
      have hEqOn : Set.EqOn (fun t : ℝ => if Real.sqrt t < ‖x - z‖ then (1 : ℝ) else 0)
          ((Set.Iio (‖x - z‖ ^ 2)).indicator (fun _ => (1 : ℝ))) (Set.Ioc (0 : ℝ) (4 * B ^ 2)) := by
        intro t ht
        have ht0 : 0 ≤ t := le_of_lt ht.1
        have hiff : Real.sqrt t < ‖x - z‖ ↔ t < ‖x - z‖ ^ 2 := by
          conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (x - z))]
          exact Real.sqrt_lt_sqrt_iff ht0
        by_cases h : t < ‖x - z‖ ^ 2
        · simp [hiff.mpr h, Set.indicator, h]
        · simp [mt hiff.mp h, Set.indicator, h]
      rw [setIntegral_congr_fun measurableSet_Ioc hEqOn, setIntegral_indicator measurableSet_Iio]
      have hinter : Set.Ioc (0 : ℝ) (4 * B ^ 2) ∩ Set.Iio (‖x - z‖ ^ 2) = Set.Ioo 0 (‖x - z‖ ^ 2) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, le_trans (le_of_lt h3) (hdist_le z hz)⟩, h3⟩
      rw [hinter, setIntegral_const, Real.volume_real_Ioo_of_le (sq_nonneg _), sub_zero, smul_eq_mul,
        mul_one]
    have hae : ∀ᵐ z ∂ν, ‖x - z‖ ^ 2 =
        ∫ t in Set.Ioc (0 : ℝ) (4 * B ^ 2),
          (if Real.sqrt t < ‖x - z‖ then (1 : ℝ) else 0) ∂volume := by
      have hKae : ∀ᵐ z ∂ν, z ∈ K := by rw [ae_iff]; exact hν_supp
      filter_upwards [hKae] with z hz using hstep z hz
    rw [integral_congr_ae hae]
    have hprod_int : Integrable (fun p : ℝ² × ℝ =>
        if Real.sqrt p.2 < ‖x - p.1‖ then (1 : ℝ) else 0)
        (ν.prod (volume.restrict (Set.Ioc (0 : ℝ) (4 * B ^ 2)))) := by
      haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (4 * B ^ 2))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun p => by split_ifs <;> norm_num)
      have hmeas : MeasurableSet {p : ℝ² × ℝ | Real.sqrt p.2 < ‖x - p.1‖} :=
        isOpen_lt (Real.continuous_sqrt.comp continuous_snd)
          ((continuous_const.sub continuous_fst).norm) |>.measurableSet
      have heq : (fun p : ℝ² × ℝ => if Real.sqrt p.2 < ‖x - p.1‖ then (1 : ℝ) else 0) =
          {p : ℝ² × ℝ | Real.sqrt p.2 < ‖x - p.1‖}.indicator (fun _ => (1 : ℝ)) := by
        ext p; simp [Set.indicator]
      rw [heq]
      exact (measurable_const.indicator hmeas).aestronglyMeasurable
    rw [integral_integral_swap (f := fun z t => if Real.sqrt t < ‖x - z‖ then (1 : ℝ) else 0) hprod_int]
    congr 1; ext t
    have hind : (fun z : ℝ² => if Real.sqrt t < ‖x - z‖ then (1 : ℝ) else 0) =
        (Metric.closedBall x (Real.sqrt t))ᶜ.indicator (fun _ => (1 : ℝ)) := by
      ext z
      simp only [Set.indicator, Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm,
        norm_sub_rev z x]
    rw [hind, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet.compl,
      Measure.real_def, smul_eq_mul, mul_one,
      prob_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  have hsq_eq : ‖p‖ ^ 2 = ‖p₀‖ ^ 2 := by
    have h1 := hsecond p hp
    have h2 := hsecond p₀ hp₀
    rw [hlayer p hp] at h1
    rw [hlayer p₀ hp₀] at h2
    have hsame : (∫ t in Set.Ioc (0 : ℝ) (4 * B ^ 2), (1 - (ν (Metric.closedBall p (Real.sqrt t))).toReal) ∂volume) =
        ∫ t in Set.Ioc (0 : ℝ) (4 * B ^ 2), (1 - (ν (Metric.closedBall p₀ (Real.sqrt t))).toReal) ∂volume := by
      congr 1; ext t; rw [heq_ball p hp p₀ hp₀ (Real.sqrt t) (Real.sqrt_nonneg t)]
    linarith
  nlinarith [norm_nonneg p, norm_nonneg p₀]

/-- Extract a single strictly increasing subsequence `φ` along which finitely many
sequences of compact sets `S a j ⊆ B̄(0, 1)` and probability measures `μ a j` all
simultaneously converge in Hausdorff distance and weakly. -/
lemma exists_common_subseq_limits (I : Finset ℝ²)
    (S : ℝ² → ℕ → Set ℝ²) (μ : ℝ² → ℕ → Measure ℝ²)
    (hcomp : ∀ a ∈ I, ∀ j, IsCompact (S a j))
    (hne : ∀ a ∈ I, ∀ j, (S a j).Nonempty)
    (hsub : ∀ a ∈ I, ∀ j, S a j ⊆ Metric.closedBall (0 : ℝ²) 1)
    (hprob : ∀ a ∈ I, ∀ j, IsProbabilityMeasure (μ a j))
    (hsupp : ∀ a ∈ I, ∀ j, μ a j (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0) :
    ∃ (φ : ℕ → ℕ) (K : ℝ² → Set ℝ²) (η : ℝ² → ProbabilityMeasure ℝ²),
      StrictMono φ ∧
      ∀ a (ha : a ∈ I), IsCompact (K a) ∧ (K a).Nonempty ∧ K a ⊆ Metric.closedBall (0 : ℝ²) 1 ∧
        (η a : Measure ℝ²) (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0 ∧
        TendstoHausdorff (fun k => S a (φ k)) (K a) ∧
        Tendsto (β := ProbabilityMeasure ℝ²) (fun k => (⟨μ a (φ k), hprob a ha (φ k)⟩ : ProbabilityMeasure ℝ²)) atTop (nhds (η a)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨id, fun _ => {0}, fun _ => ⟨Measure.dirac 0, inferInstance⟩, strictMono_id, ?_⟩
    intro a ha; exact absurd ha (Finset.notMem_empty a)
  | @insert a₀ s ha₀ ih =>
    have hcomp_s : ∀ a ∈ s, ∀ j, IsCompact (S a j) := fun a ha => hcomp a (Finset.mem_insert_of_mem ha)
    have hne_s : ∀ a ∈ s, ∀ j, (S a j).Nonempty := fun a ha => hne a (Finset.mem_insert_of_mem ha)
    have hsub_s : ∀ a ∈ s, ∀ j, S a j ⊆ Metric.closedBall (0 : ℝ²) 1 := fun a ha => hsub a (Finset.mem_insert_of_mem ha)
    have hprob_s : ∀ a ∈ s, ∀ j, IsProbabilityMeasure (μ a j) := fun a ha => hprob a (Finset.mem_insert_of_mem ha)
    have hsupp_s : ∀ a ∈ s, ∀ j, μ a j (Metric.closedBall (0 : ℝ²) 1)ᶜ = 0 := fun a ha => hsupp a (Finset.mem_insert_of_mem ha)
    obtain ⟨φ₁, K₁, η₁, hφ₁_mono, h1⟩ := ih hcomp_s hne_s hsub_s hprob_s hsupp_s
    have ha₀_mem : a₀ ∈ insert a₀ s := Finset.mem_insert_self a₀ s
    obtain ⟨φ₂, K₀, hφ₂_mono, hK₀_comp, hK₀_ne, hK₀_sub, hH₀⟩ :=
      exists_subseq_hausdorff_limit (fun k => S a₀ (φ₁ k))
        (fun k => hcomp a₀ ha₀_mem (φ₁ k))
        (fun k => hne a₀ ha₀_mem (φ₁ k))
        (fun k => hsub a₀ ha₀_mem (φ₁ k))
    obtain ⟨φ₃, ν₀, hν₀_prob, hφ₃_mono, hν₀_supp, hW₀⟩ :=
      exists_subseq_weak_limit (fun k => μ a₀ (φ₁ (φ₂ k)))
        (fun k => hprob a₀ ha₀_mem (φ₁ (φ₂ k)))
        (fun k => hsupp a₀ ha₀_mem (φ₁ (φ₂ k)))
    refine ⟨φ₁ ∘ φ₂ ∘ φ₃,
      fun a => if a = a₀ then K₀ else K₁ a,
      fun a => if a = a₀ then ⟨ν₀, hν₀_prob⟩ else η₁ a,
      hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono), ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | has
    · simp only [↓reduceIte, Function.comp_apply]
      refine ⟨hK₀_comp, hK₀_ne, hK₀_sub, hν₀_supp, ?_, hW₀⟩
      intro ε hε
      exact (hφ₃_mono.tendsto_atTop.eventually (hH₀ ε hε))
    · have hne_a : a ≠ a₀ := fun heq => ha₀ (heq ▸ has)
      simp only [hne_a, ↓reduceIte, Function.comp_apply]
      obtain ⟨hc, hne', hs', hsu', hH', hW'⟩ := h1 a has
      refine ⟨hc, hne', hs', hsu', ?_, ?_⟩
      · intro ε hε
        exact ((hφ₂_mono.comp hφ₃_mono).tendsto_atTop.eventually (hH' ε hε))
      · exact hW'.comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop

end Erdos655.PTS
