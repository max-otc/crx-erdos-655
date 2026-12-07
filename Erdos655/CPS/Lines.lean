module

public import Erdos655.Basic

@[expose] public section

/-!
# CPS L1: polynomials on lines

Restriction of `P : MvPolynomial (Fin 3) 𝕜` to a parametrised line `t ↦ a + t • v` is a univariate
polynomial of degree at most `P.totalDegree`. Vanishing at more than `P.totalDegree` points of a
line gives vanishing on the whole line. Lines as `AffineSubspace`s (`IsLineK`) are parametrised
lines with a nonzero direction.

Everything holds over a field `𝕜`. `IsLineK`, `IsPlaneK`, `IsRegulusK` are the field versions of
`IsLine3D`, `IsPlane3D`, `IsRegulus` (Basic.lean), which are their instances at `ℝ` (`Iff.rfl`).
-/

open Polynomial

namespace Erdos655.CPS

variable {𝕜 : Type*} [Field 𝕜]

/-! ### Lines, planes and reguli over a field -/

/-- A line in `𝕜³ = Fin 3 → 𝕜`. -/
def IsLineK (L : AffineSubspace 𝕜 (Fin 3 → 𝕜)) : Prop := Module.finrank 𝕜 L.direction = 1

/-- A plane in `𝕜³ = Fin 3 → 𝕜`. -/
def IsPlaneK (Pl : AffineSubspace 𝕜 (Fin 3 → 𝕜)) : Prop := Module.finrank 𝕜 Pl.direction = 2

/-- A regulus in `𝕜³`: a `GL(4, 𝕜)` image of `{v₀ v₃ = v₁ v₂}`. -/
def IsRegulusK (R : Set (Fin 3 → 𝕜)) : Prop :=
  ∃ M : Matrix.GeneralLinearGroup (Fin 4) 𝕜,
    R = {p : Fin 3 → 𝕜 |
      let v := M.val.mulVec ![p 0, p 1, p 2, 1]
      v 0 * v 3 = v 1 * v 2}

lemma isLine3D_iff_isLineK (L : AffineSubspace ℝ (Fin 3 → ℝ)) : IsLine3D L ↔ IsLineK L := Iff.rfl

lemma isPlane3D_iff_isPlaneK (Pl : AffineSubspace ℝ (Fin 3 → ℝ)) :
    IsPlane3D Pl ↔ IsPlaneK Pl := Iff.rfl

lemma isRegulus_iff_isRegulusK (R : Set (Fin 3 → ℝ)) : IsRegulus R ↔ IsRegulusK R := Iff.rfl

/-- Zero set of a polynomial on `𝕜³`. -/
def zeroSet (P : MvPolynomial (Fin 3) 𝕜) : Set (Fin 3 → 𝕜) := {x | MvPolynomial.eval x P = 0}

@[simp] lemma mem_zeroSet {P : MvPolynomial (Fin 3) 𝕜} {x : Fin 3 → 𝕜} :
    x ∈ zeroSet P ↔ MvPolynomial.eval x P = 0 := Iff.rfl

/-- The parametrised line `{a + t • v | t : 𝕜}` in `𝕜³`. -/
def line (a v : Fin 3 → 𝕜) : Set (Fin 3 → 𝕜) := Set.range fun t : 𝕜 => a + t • v

lemma mem_line {a v x : Fin 3 → 𝕜} : x ∈ line a v ↔ ∃ t : 𝕜, a + t • v = x := Iff.rfl

/-- Restriction of `P` to the line `t ↦ a + t • v`, as a univariate polynomial in `t`. -/
noncomputable def restrictLine (P : MvPolynomial (Fin 3) 𝕜) (a v : Fin 3 → 𝕜) : 𝕜[X] :=
  MvPolynomial.aeval (fun i => C (a i) + C (v i) * X) P

lemma eval_restrictLine (P : MvPolynomial (Fin 3) 𝕜) (a v : Fin 3 → 𝕜) (t : 𝕜) :
    (restrictLine P a v).eval t = MvPolynomial.eval (a + t • v) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [restrictLine]
  | add p q hp hq =>
    simp only [restrictLine, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [restrictLine, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X] at hp ⊢
    rw [hp]
    simp only [MvPolynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma natDegree_linear_le' (a b : 𝕜) : (C a + C b * X : 𝕜[X]).natDegree ≤ 1 := by
  rw [add_comm]
  exact Polynomial.natDegree_linear_le

/-- L1: the restriction to a line has degree at most the total degree. -/
theorem natDegree_restrictLine_le (P : MvPolynomial (Fin 3) 𝕜) (a v : Fin 3 → 𝕜) :
    (restrictLine P a v).natDegree ≤ P.totalDegree := by
  classical
  unfold restrictLine
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : ∀ c : 𝕜, (algebraMap 𝕜 𝕜[X] c).natDegree = 0 := fun c => by
    rw [Polynomial.algebraMap_eq]; exact Polynomial.natDegree_C _
  rw [h1, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Polynomial.natDegree_pow_le).trans ?_
  calc s i * (C (a i) + C (v i) * X : 𝕜[X]).natDegree ≤ s i * 1 :=
        Nat.mul_le_mul_left _ (natDegree_linear_le' _ _)
    _ = s i := mul_one _

lemma restrictLine_eq_zero_of_card {P : MvPolynomial (Fin 3) 𝕜} {a v : Fin 3 → 𝕜} (S : Finset 𝕜)
    (hS : P.totalDegree < S.card) (h : ∀ t ∈ S, MvPolynomial.eval (a + t • v) P = 0) :
    restrictLine P a v = 0 :=
  Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
    (fun t ht => by rw [eval_restrictLine]; exact h t ht)
    (lt_of_le_of_lt (natDegree_restrictLine_le P a v) hS)

/-- L1: vanishing at more than `deg P` parameters of a line gives vanishing on the line. -/
theorem line_subset_of_card {P : MvPolynomial (Fin 3) 𝕜} {a v : Fin 3 → 𝕜} (S : Finset 𝕜)
    (hS : P.totalDegree < S.card) (h : ∀ t ∈ S, MvPolynomial.eval (a + t • v) P = 0) :
    line a v ⊆ zeroSet P := by
  rintro x ⟨t, rfl⟩
  have := congrArg (Polynomial.eval t) (restrictLine_eq_zero_of_card S hS h)
  rwa [eval_restrictLine, Polynomial.eval_zero] at this

/-- L1 / L3(i): a line not contained in `Z P` meets it in at most `deg P` parameters. -/
theorem card_le_of_not_subset {P : MvPolynomial (Fin 3) 𝕜} {a v : Fin 3 → 𝕜}
    (hP : ¬ line a v ⊆ zeroSet P) (S : Finset 𝕜)
    (h : ∀ t ∈ S, MvPolynomial.eval (a + t • v) P = 0) : S.card ≤ P.totalDegree := by
  by_contra hc
  exact hP (line_subset_of_card S (not_le.mp hc) h)

/-! ### Lines as affine subspaces -/

/-- The affine line through `a` with direction `v`. -/
def lineAS (a v : Fin 3 → 𝕜) : AffineSubspace 𝕜 (Fin 3 → 𝕜) :=
  AffineSubspace.mk' a (Submodule.span 𝕜 {v})

lemma mem_lineAS {a v x : Fin 3 → 𝕜} : x ∈ lineAS a v ↔ ∃ t : 𝕜, t • v = x - a := by
  have ha : a ∈ lineAS a v := AffineSubspace.self_mem_mk' a _
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem ha, lineAS,
    AffineSubspace.direction_mk', vsub_eq_sub, Submodule.mem_span_singleton]

@[simp] lemma coe_lineAS (a v : Fin 3 → 𝕜) : (lineAS a v : Set (Fin 3 → 𝕜)) = line a v := by
  ext x
  rw [SetLike.mem_coe, mem_lineAS, mem_line]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [ht]; abel⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by abel⟩

lemma isLineK_lineAS (a : Fin 3 → 𝕜) {v : Fin 3 → 𝕜} (hv : v ≠ 0) : IsLineK (lineAS a v) := by
  unfold IsLineK lineAS
  rw [AffineSubspace.direction_mk']
  exact finrank_span_singleton hv

lemma isLine3D_lineAS (a : Fin 3 → ℝ) {v : Fin 3 → ℝ} (hv : v ≠ 0) : IsLine3D (lineAS a v) :=
  isLineK_lineAS a hv

/-- G: an `IsLineK` subspace is a parametrised line with nonzero direction. -/
theorem IsLineK.exists_eq_line {L : AffineSubspace 𝕜 (Fin 3 → 𝕜)} (hL : IsLineK L) :
    ∃ a v : Fin 3 → 𝕜, v ≠ 0 ∧ (L : Set (Fin 3 → 𝕜)) = line a v := by
  obtain ⟨a, ha⟩ : (L : Set (Fin 3 → 𝕜)).Nonempty := by
    rw [AffineSubspace.nonempty_iff_ne_bot]
    rintro rfl
    unfold IsLineK at hL
    rw [AffineSubspace.direction_bot] at hL
    simp at hL
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp hL
  refine ⟨a, (v : Fin 3 → 𝕜), fun h => hv0 (Subtype.ext h), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := hv ⟨x -ᵥ a, (AffineSubspace.vsub_right_mem_direction_iff_mem ha x).mpr hx⟩
    refine ⟨c, ?_⟩
    have hc' := congrArg Subtype.val hc
    simp only [SetLike.val_smul, vsub_eq_sub] at hc'
    show a + c • (v : Fin 3 → 𝕜) = x
    rw [hc']
    abel
  · rintro ⟨t, rfl⟩
    show a + t • (v : Fin 3 → 𝕜) ∈ L
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem ha]
    simp only [vsub_eq_sub, add_sub_cancel_left]
    exact L.direction.smul_mem t v.2

/-- G: an `IsLine3D` subspace is a parametrised line with nonzero direction. -/
theorem IsLine3D.exists_eq_line {L : AffineSubspace ℝ (Fin 3 → ℝ)} (hL : IsLine3D L) :
    ∃ a v : Fin 3 → ℝ, v ≠ 0 ∧ (L : Set (Fin 3 → ℝ)) = line a v :=
  IsLineK.exists_eq_line hL

/-- L1 / L3(i) for an `IsLineK` line: if `L ⊄ Z P` then `L ∩ Z P` has at most `deg P` points. -/
theorem card_inter_le_of_not_subsetK {P : MvPolynomial (Fin 3) 𝕜}
    {L : AffineSubspace 𝕜 (Fin 3 → 𝕜)} (hL : IsLineK L)
    (hP : ¬ (L : Set (Fin 3 → 𝕜)) ⊆ zeroSet P) (T : Finset (Fin 3 → 𝕜))
    (hT : ∀ x ∈ T, x ∈ L ∧ MvPolynomial.eval x P = 0) : T.card ≤ P.totalDegree := by
  classical
  obtain ⟨a, v, hv, hLe⟩ := IsLineK.exists_eq_line hL
  have hpar : ∀ x ∈ T, ∃ t : 𝕜, a + t • v = x := fun x hx => by
    have := (hT x hx).1
    rw [← SetLike.mem_coe, hLe] at this
    exact this
  choose! g hg using hpar
  have hinj : Set.InjOn g T := fun x hx y hy hxy => by
    rw [← hg x hx, ← hg y hy, hxy]
  rw [← Finset.card_image_of_injOn hinj]
  rw [hLe] at hP
  refine card_le_of_not_subset hP _ fun t ht => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
  rw [hg x hx]
  exact (hT x hx).2

/-- L1 / L3(i) for an `IsLine3D` line: if `L ⊄ Z P` then `L ∩ Z P` has at most `deg P` points. -/
theorem card_inter_le_of_not_subset {P : MvPolynomial (Fin 3) ℝ}
    {L : AffineSubspace ℝ (Fin 3 → ℝ)} (hL : IsLine3D L)
    (hP : ¬ (L : Set (Fin 3 → ℝ)) ⊆ zeroSet P) (T : Finset (Fin 3 → ℝ))
    (hT : ∀ x ∈ T, x ∈ L ∧ MvPolynomial.eval x P = 0) : T.card ≤ P.totalDegree :=
  card_inter_le_of_not_subsetK hL hP T hT

/-! ### Derivative of the restriction (first Taylor coefficient) -/

lemma derivative_restrictLine (P : MvPolynomial (Fin 3) 𝕜) (a v : Fin 3 → 𝕜) :
    derivative (restrictLine P a v) =
      ∑ i, C (v i) * restrictLine (MvPolynomial.pderiv i P) a v := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [restrictLine]
  | add p q hp hq =>
    simp only [restrictLine, map_add] at hp hq ⊢
    rw [hp, hq, ← Finset.sum_add_distrib]
    simp only [mul_add]
  | mul_X p j hp =>
    simp only [restrictLine, map_mul, Polynomial.derivative_mul, MvPolynomial.aeval_X,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add] at hp ⊢
    rw [hp]
    fin_cases j <;>
      simp [Fin.sum_univ_three, Pi.single_apply] <;> ring

/-- The derivative of `t ↦ P (a + t • v)` at `t` is `∑ i, v i * ∂ᵢP (a + t • v)`. -/
lemma eval_derivative_restrictLine (P : MvPolynomial (Fin 3) 𝕜) (a v : Fin 3 → 𝕜) (t : 𝕜) :
    (derivative (restrictLine P a v)).eval t =
      ∑ i, v i * MvPolynomial.eval (a + t • v) (MvPolynomial.pderiv i P) := by
  rw [derivative_restrictLine, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_restrictLine]

end Erdos655.CPS
