module

public import Erdos655.PdZ.Param

@[expose] public section

open Finset EuclideanGeometry Polynomial

namespace Erdos655.PdZ2

/-!
# PdZ2: monotone pieces and chains (B6, B7, B8)

`N/Q²` has derivative `(N'Q - 2NQ')/Q³`. Between consecutive roots of `(N'Q - 2NQ') Q` the
sign of the derivative is constant, so `N/Q²` is strictly monotone there.
-/

/-- Numerator of the derivative of `N / Q²`. -/
noncomputable def dnum (N Q : ℝ[X]) : ℝ[X] := derivative N * Q - 2 * N * derivative Q

lemma hasDerivAt_ratio (N Q : ℝ[X]) {t : ℝ} (ht : Q.eval t ≠ 0) :
    HasDerivAt (fun s => N.eval s / Q.eval s ^ 2) ((dnum N Q).eval t / Q.eval t ^ 3) t := by
  have h := (N.hasDerivAt t).div ((Q.hasDerivAt t).pow 2) (pow_ne_zero 2 ht)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 ht)) (pow_ne_zero 3 ht)]
  simp only [dnum, eval_sub, eval_mul, eval_ofNat, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

lemma natDegree_dnum_le {N Q : ℝ[X]} (hN : N.natDegree ≤ 4) (hQ : Q.natDegree ≤ 2) :
    (dnum N Q).natDegree ≤ 5 := by
  unfold dnum
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · have h1 := natDegree_derivative_le N
    exact le_trans natDegree_mul_le (by omega)
  · have h1 : (2 * N).natDegree ≤ 4 := by
      refine le_trans natDegree_mul_le ?_
      rw [natDegree_ofNat]; omega
    have h2 := natDegree_derivative_le Q
    exact le_trans natDegree_mul_le (by omega)

lemma ratio_strictMonoOn (N Q : ℝ[X]) {a b : ℝ} (hQ : ∀ s ∈ Set.Icc a b, Q.eval s ≠ 0)
    (hpos : ∀ s ∈ Set.Icc a b, 0 < (dnum N Q).eval s * Q.eval s) :
    StrictMonoOn (fun s => N.eval s / Q.eval s ^ 2) (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · intro s hs
    exact (hasDerivAt_ratio N Q (hQ s hs)).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hs' := Set.Ioo_subset_Icc_self hs
    rw [(hasDerivAt_ratio N Q (hQ s hs')).deriv]
    have hq := hQ s hs'
    have e : (dnum N Q).eval s / Q.eval s ^ 3
        = ((dnum N Q).eval s * Q.eval s) / (Q.eval s ^ 2) ^ 2 := by
      rw [div_eq_div_iff (pow_ne_zero 3 hq) (by positivity)]; ring
    rw [e]
    exact div_pos (hpos s hs') (by positivity)

lemma ratio_strictAntiOn (N Q : ℝ[X]) {a b : ℝ} (hQ : ∀ s ∈ Set.Icc a b, Q.eval s ≠ 0)
    (hneg : ∀ s ∈ Set.Icc a b, (dnum N Q).eval s * Q.eval s < 0) :
    StrictAntiOn (fun s => N.eval s / Q.eval s ^ 2) (Set.Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
  · intro s hs
    exact (hasDerivAt_ratio N Q (hQ s hs)).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hs' := Set.Ioo_subset_Icc_self hs
    rw [(hasDerivAt_ratio N Q (hQ s hs')).deriv]
    have hq := hQ s hs'
    have e : (dnum N Q).eval s / Q.eval s ^ 3
        = ((dnum N Q).eval s * Q.eval s) / (Q.eval s ^ 2) ^ 2 := by
      rw [div_eq_div_iff (pow_ne_zero 3 hq) (by positivity)]; ring
    rw [e]
    exact div_neg_of_neg_of_pos (hneg s hs') (by positivity)

/-- **B6.** -/
lemma piecewise_strictMono (N Q : ℝ[X]) (hN : N.natDegree ≤ 4) (hQ0 : Q ≠ 0)
    (hQ : Q.natDegree ≤ 2) (hR : N.derivative * Q - 2 * N * Q.derivative ≠ 0) :
    ∃ (κ : ℝ → Fin 16) (up : Fin 16 → Bool), ∀ t t', κ t = κ t' → Q.eval t ≠ 0 →
      Q.eval t' ≠ 0 → t < t' →
        if up (κ t) then N.eval t / Q.eval t ^ 2 < N.eval t' / Q.eval t' ^ 2
        else N.eval t' / Q.eval t' ^ 2 < N.eval t / Q.eval t ^ 2 := by
  classical
  have hR' : dnum N Q ≠ 0 := hR
  have hP : dnum N Q * Q ≠ 0 := mul_ne_zero hR' hQ0
  have hcard : (dnum N Q * Q).roots.toFinset.card ≤ 7 := by
    refine le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) ?_)
    refine le_trans natDegree_mul_le ?_
    have := natDegree_dnum_le hN hQ
    omega
  set rts := (dnum N Q * Q).roots.toFinset with hrts
  have mem_rts : ∀ s, (dnum N Q * Q).eval s = 0 → s ∈ rts := fun s hs => by
    rw [hrts, Multiset.mem_toFinset, mem_roots hP]; exact hs
  have cnt_lt : ∀ t, (rts.filter (· < t)).card + (rts.filter (· ≤ t)).card < 16 := fun t => by
    have := Finset.card_filter_le rts (· < t)
    have := Finset.card_filter_le rts (· ≤ t)
    omega
  have sub_lt : ∀ {a b : ℝ}, a ≤ b → rts.filter (· < a) ⊆ rts.filter (· < b) :=
    fun hab x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩
  have sub_le : ∀ {a b : ℝ}, a ≤ b → rts.filter (· ≤ a) ⊆ rts.filter (· ≤ b) :=
    fun hab x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, le_trans hx.2 hab⟩
  let κ : ℝ → Fin 16 := fun t =>
    ⟨(rts.filter (· < t)).card + (rts.filter (· ≤ t)).card, cnt_lt t⟩
  have eqs : ∀ {t t' : ℝ}, κ t = κ t' → t ≤ t' →
      rts.filter (· < t) = rts.filter (· < t') ∧ rts.filter (· ≤ t) = rts.filter (· ≤ t') := by
    intro t t' hκ htt'
    have hv : (rts.filter (· < t)).card + (rts.filter (· ≤ t)).card
        = (rts.filter (· < t')).card + (rts.filter (· ≤ t')).card := congrArg Fin.val hκ
    have c1 := Finset.card_le_card (sub_lt htt')
    have c2 := Finset.card_le_card (sub_le htt')
    exact ⟨Finset.eq_of_subset_of_card_le (sub_lt htt') (by omega),
      Finset.eq_of_subset_of_card_le (sub_le htt') (by omega)⟩
  have noroot : ∀ t t', κ t = κ t' → t < t' → ∀ s ∈ Set.Icc t t',
      (dnum N Q * Q).eval s ≠ 0 := by
    intro t t' hκ htt' s hs hPs
    obtain ⟨e1, e2⟩ := eqs hκ htt'.le
    have hsm := mem_rts s hPs
    rcases lt_or_eq_of_le hs.2 with h | h
    · have : s ∈ rts.filter (· < t') := Finset.mem_filter.mpr ⟨hsm, h⟩
      rw [← e1, Finset.mem_filter] at this
      exact absurd this.2 (not_lt.mpr hs.1)
    · have : s ∈ rts.filter (· ≤ t') := Finset.mem_filter.mpr ⟨hsm, h.le⟩
      rw [← e2, Finset.mem_filter] at this
      linarith [this.2]
  have convex : ∀ t t' s, κ t = κ t' → t ≤ s → s ≤ t' → κ s = κ t := by
    intro t t' s hκ h1 h2
    obtain ⟨e1, e2⟩ := eqs hκ (h1.trans h2)
    have a1 := Finset.card_le_card (sub_lt h1)
    have a2 := Finset.card_le_card (sub_lt h2)
    have a3 := Finset.card_le_card (sub_le h1)
    have a4 := Finset.card_le_card (sub_le h2)
    rw [e1] at a1
    rw [e2] at a3
    apply Fin.ext
    show (rts.filter (· < s)).card + (rts.filter (· ≤ s)).card
      = (rts.filter (· < t)).card + (rts.filter (· ≤ t)).card
    rw [e1, e2]
    omega
  have sign : ∀ s s', κ s = κ s' → 0 < (dnum N Q * Q).eval s →
      0 < (dnum N Q * Q).eval s' := by
    intro s s' hκ hs
    by_contra hneg
    have hle : (dnum N Q * Q).eval s' ≤ 0 := not_lt.mp hneg
    have hcont : ∀ a b : ℝ, ContinuousOn (fun x => (dnum N Q * Q).eval x) (Set.Icc a b) :=
      fun a b => (dnum N Q * Q).continuous.continuousOn
    rcases lt_trichotomy s s' with h | h | h
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' h.le (hcont s s') ⟨hle, hs.le⟩
      exact noroot s s' hκ h r hr hr0
    · subst h; linarith
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc h.le (hcont s' s) ⟨hle, hs.le⟩
      exact noroot s' s hκ.symm h r hr hr0
  refine ⟨κ, fun k => decide (∃ s, κ s = k ∧ 0 < (dnum N Q * Q).eval s), ?_⟩
  intro t t' hκ _ _ htt'
  have hnz := noroot t t' hκ htt'
  have hQnz : ∀ s ∈ Set.Icc t t', Q.eval s ≠ 0 := fun s hs h =>
    hnz s hs (by rw [eval_mul, h, mul_zero])
  have hclass : ∀ s ∈ Set.Icc t t', κ s = κ t := fun s hs => convex t t' s hκ hs.1 hs.2
  have ht_mem : t ∈ Set.Icc t t' := ⟨le_rfl, htt'.le⟩
  have ht'_mem : t' ∈ Set.Icc t t' := ⟨htt'.le, le_rfl⟩
  split_ifs with hc
  · obtain ⟨s0, hs0, hs0pos⟩ := of_decide_eq_true hc
    have hpos : ∀ s ∈ Set.Icc t t', 0 < (dnum N Q).eval s * Q.eval s := fun s hs => by
      rw [← eval_mul]; exact sign s0 s (hs0.trans (hclass s hs).symm) hs0pos
    exact ratio_strictMonoOn N Q hQnz hpos ht_mem ht'_mem htt'
  · have hup : ¬ ∃ s, κ s = κ t ∧ 0 < (dnum N Q * Q).eval s := fun h => hc (decide_eq_true h)
    have hneg : ∀ s ∈ Set.Icc t t', (dnum N Q).eval s * Q.eval s < 0 := fun s hs => by
      rw [← eval_mul]
      rcases lt_or_gt_of_ne (hnz s hs) with h | h
      · exact h
      · exact absurd ⟨s, hclass s hs, h⟩ hup
    exact ratio_strictAntiOn N Q hQnz hneg ht_mem ht'_mem htt'

/-! ## B7 -/

/-- **B7** (with the hypothesis `hZ2`). Without a second point the
statement fails: `f = X₀² + X₁²`, `z₀ = 0` give `Z = {0}`, `L ≡ 0` and `N'Q - 2NQ' ≡ 0`. -/
lemma derivNum_ne_zero {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) (hZ2 : ∃ z ∈ polyZeroSet f, z ≠ z₀) (p : ℝ²) :
    (Npol f z₀ p).derivative * Qpol f - 2 * Npol f z₀ p * (Qpol f).derivative ≠ 0 := by
  classical
  intro hR
  have hR' : dnum (Npol f z₀ p) (Qpol f) = 0 := hR
  obtain ⟨M, hM⟩ := exists_Ioi_subset_Dom hf hz₀ hZ2
  have hconst : ∀ a b : ℝ, M < a → a < b →
      (Npol f z₀ p).eval a / (Qpol f).eval a ^ 2
        = (Npol f z₀ p).eval b / (Qpol f).eval b ^ 2 := by
    intro a b ha hab
    have hQ : ∀ x, a ≤ x → (Qpol f).eval x ≠ 0 := fun x hx => (hM x (by linarith)).1
    obtain ⟨c, -, hcd⟩ := exists_hasDerivAt_eq_slope
      (fun s => (Npol f z₀ p).eval s / (Qpol f).eval s ^ 2)
      (fun s => (dnum (Npol f z₀ p) (Qpol f)).eval s / (Qpol f).eval s ^ 3) hab
      (fun x hx => (hasDerivAt_ratio _ _ (hQ x hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hasDerivAt_ratio _ _ (hQ x hx.1.le))
    rw [hR', eval_zero, zero_div] at hcd
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have h0 := hcd.symm
    rw [div_eq_zero_iff] at h0
    rcases h0 with h | h
    · linarith
    · exact absurd h hba
  have hval : ∀ t, M < t → (Npol f z₀ p).eval t / (Qpol f).eval t ^ 2
      = (Npol f z₀ p).eval (M + 1) / (Qpol f).eval (M + 1) ^ 2 := by
    intro t ht
    rcases lt_trichotomy t (M + 1) with h | h | h
    · exact hconst t (M + 1) ht h
    · rw [h]
    · exact (hconst (M + 1) t (by linarith) h).symm
  have hdist : ∀ t, M < t → dist (par f z₀ t) p
      = Real.sqrt ((Npol f z₀ p).eval (M + 1) / (Qpol f).eval (M + 1) ^ 2) := by
    intro t ht
    rw [← Real.sqrt_sq (dist_nonneg (x := par f z₀ t) (y := p)),
      dist_par_sq f z₀ p (hM t ht).1, hval t ht]
  obtain ⟨s, hs5, hsM⟩ := exists_five_reals M
  have hsD : (s : Set ℝ) ⊆ Dom f z₀ := fun t ht => hM t (hsM t ht)
  have hsub : (s.image (par f z₀) : Set ℝ²) ⊆ polyZeroSet f ∩
      Metric.sphere p (Real.sqrt ((Npol f z₀ p).eval (M + 1) / (Qpol f).eval (M + 1) ^ 2)) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨par_mem hf hz₀ (hsD ht), hdist t (hsM t ht)⟩
  have := hf.sphere_card_le_four p _ hsub
  rw [card_image_par f z₀ hsD, hs5] at this
  omega

/-! ## B8 -/

lemma chain_logic {A B p q : ℝ} {u v : Bool} (hbx : if u then A < B else B < A)
    (hd1 : p < q → if v then A < B else B < A) (hd2 : q < p → if v then B < A else A < B)
    (hd3 : p = q → A = B) : if (u == v) then p < q else q < p := by
  rcases lt_trichotomy p q with h | h | h
  · have h' := hd1 h
    cases u <;> cases v <;> simp at hbx h' ⊢ <;> linarith
  · exfalso
    have h' := hd3 h
    cases u <;> simp at hbx <;> linarith
  · have h' := hd2 h
    cases u <;> cases v <;> simp at hbx h' ⊢ <;> linarith

lemma ite_lt_ne {c : Bool} {A B : ℝ} (h : if c then A < B else B < A) : A ≠ B := by
  intro hAB; subst hAB; cases c <;> simp at h

/-- **B8.** On one class of `κ`, the incidences of the curve `(b, d)` form a chain. -/
lemma curve_chains {f : MvPolynomial (Fin 2) ℝ} (hf : Conic f) {z₀ : ℝ²}
    (hz₀ : z₀ ∈ polyZeroSet f) (b d : ℝ) :
    ∃ (κ : ℝ × ℝ → Fin 16 × Fin 16) (s : Fin 16 × Fin 16 → Bool), ∀ x y : ℝ × ℝ,
      x.1 ∈ Dom f z₀ → x.2 ∈ Dom f z₀ → y.1 ∈ Dom f z₀ → y.2 ∈ Dom f z₀ →
      Inc f z₀ x (b, d) → Inc f z₀ y (b, d) → κ x = κ y →
        (x.1 = y.1 → x = y) ∧ (x.1 < y.1 → if s (κ x) then x.2 < y.2 else y.2 < x.2) := by
  classical
  by_cases hZ2 : ∃ z ∈ polyZeroSet f, z ≠ z₀
  swap
  · refine ⟨fun _ => 0, fun _ => true, fun x y hx1 _ _ _ _ _ _ => ?_⟩
    exact absurd ⟨par f z₀ x.1, par_mem hf hz₀ hx1, par_ne hx1⟩ hZ2
  obtain ⟨κb, ub, hb⟩ := piecewise_strictMono (Npol f z₀ (par f z₀ b)) (Qpol f)
    (Npol_natDegree_le _ _ _) (Qpol_ne_zero hf hz₀) (Qpol_natDegree_le f)
    (derivNum_ne_zero hf hz₀ hZ2 _)
  obtain ⟨κd, ud, hd⟩ := piecewise_strictMono (Npol f z₀ (par f z₀ d)) (Qpol f)
    (Npol_natDegree_le _ _ _) (Qpol_ne_zero hf hz₀) (Qpol_natDegree_le f)
    (derivNum_ne_zero hf hz₀ hZ2 _)
  refine ⟨fun x => (κb x.1, κd x.2), fun k => (ub k.1 == ud k.2), ?_⟩
  intro x y hx1 hx2 hy1 hy2 hix hiy hκ
  have hκ1 : κb x.1 = κb y.1 := congrArg Prod.fst hκ
  have hκ2 : κd x.2 = κd y.2 := congrArg Prod.snd hκ
  have val : ∀ z : ℝ × ℝ, z.1 ∈ Dom f z₀ → z.2 ∈ Dom f z₀ → Inc f z₀ z (b, d) →
      (Npol f z₀ (par f z₀ b)).eval z.1 / (Qpol f).eval z.1 ^ 2
        = (Npol f z₀ (par f z₀ d)).eval z.2 / (Qpol f).eval z.2 ^ 2 := by
    intro z h1 h2 hi
    rw [← dist_par_sq f z₀ _ h1.1, ← dist_par_sq f z₀ _ h2.1]
    exact congrArg (· ^ 2) hi
  have vx := val x hx1 hx2 hix
  have vy := val y hy1 hy2 hiy
  constructor
  · intro h1
    have hv : (Npol f z₀ (par f z₀ d)).eval x.2 / (Qpol f).eval x.2 ^ 2
        = (Npol f z₀ (par f z₀ d)).eval y.2 / (Qpol f).eval y.2 ^ 2 := by
      rw [← vx, ← vy, h1]
    have h2 : x.2 = y.2 := by
      rcases lt_trichotomy x.2 y.2 with h | h | h
      · exact absurd hv (ite_lt_ne (hd x.2 y.2 hκ2 hx2.1 hy2.1 h))
      · exact h
      · exact absurd hv.symm (ite_lt_ne (hd y.2 x.2 hκ2.symm hy2.1 hx2.1 h))
    exact Prod.ext h1 h2
  · intro h1
    have hbx := hb x.1 y.1 hκ1 hx1.1 hy1.1 h1
    rw [vx, vy] at hbx
    have hd2 : y.2 < x.2 → if ud (κd x.2) then
        (Npol f z₀ (par f z₀ d)).eval y.2 / (Qpol f).eval y.2 ^ 2
          < (Npol f z₀ (par f z₀ d)).eval x.2 / (Qpol f).eval x.2 ^ 2
        else (Npol f z₀ (par f z₀ d)).eval x.2 / (Qpol f).eval x.2 ^ 2
          < (Npol f z₀ (par f z₀ d)).eval y.2 / (Qpol f).eval y.2 ^ 2 := fun h => by
      have := hd y.2 x.2 hκ2.symm hy2.1 hx2.1 h
      rwa [← hκ2] at this
    exact chain_logic hbx (fun h => hd x.2 y.2 hκ2 hx2.1 hy2.1 h) hd2 (fun h => by rw [h])

end Erdos655.PdZ2
