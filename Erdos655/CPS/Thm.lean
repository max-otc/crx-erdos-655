module

public import Erdos655.CPS.Induct
public import Erdos655.Hypotheses

@[expose] public section

/-!
# CPS L13: `HypCPS` from the key lemma L10

`hypCPS_of_L10`: `HypCPS` (Cardinal–Payne–Solomon Theorem 3.4) with `C₁ = 10⁵`, for every
`s ≥ 0`. The bound is `cps_bound` (Induct.lean), whose induction already carries the `s · m`
term; no separate heavy-surface removal is needed. `m √m = m ^ (3/2)` converts the form.
-/

namespace Erdos655.CPS

lemma rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- **CPS L13.** `HypCPS` holds, given the key lemma L10 (`FewRichLines`). -/
theorem hypCPS_of_L10 (hL10 : FewRichLines) : HypCPS := by
  refine ⟨100000, by norm_num, fun ℒ s hs hℒ hpl hreg P hP => ?_⟩
  rw [rpow_three_halves _ (Nat.cast_nonneg _)]
  exact cps_bound hL10 ℒ s hs hℒ hpl hreg P hP

end Erdos655.CPS
