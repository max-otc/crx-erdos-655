module

public import Erdos655.CPS.Elim

@[expose] public section

/-!
# CPS L3: Bezout for lines

Two relatively prime polynomials `P, Q` on `𝕜³` (`𝕜` a field of characteristic zero) have at most
`(deg P + deg Q)²` common lines. `card_common_lines_leK` is the field form; `card_common_lines_le`
is its real instance.

Proof. Shear coordinates `q = newC s p` with a generic `s`; in them the projection along the first
coordinate maps distinct common lines to distinct non-horizontal lines of the plane. `R = elim`
(the resultant in the first variable) is nonzero of degree `≤ (deg P + deg Q)²` and vanishes on
these projected lines. A generic horizontal slice `q₂ = c` meets them in distinct points, all roots
of the nonzero univariate polynomial `R(·, c)` of degree `≤ deg R`.
-/

open Polynomial

namespace Erdos655.CPS

variable {𝕜 : Type*} [Field 𝕜]

/-! ### Shear coordinates -/

/-- Old coordinates of the point with shear coordinates `q`. -/
def oldC (s : 𝕜) (q : Fin 3 → 𝕜) : Fin 3 → 𝕜 :=
  ![q 0, q 1 + s * q 0, q 2 + s ^ 2 * q 0 - s ^ 3 * q 1]

/-- Shear coordinates of the point `p`. -/
def newC (s : 𝕜) (p : Fin 3 → 𝕜) : Fin 3 → 𝕜 :=
  ![p 0, p 1 - s * p 0, p 2 - (s ^ 2 + s ^ 4) * p 0 + s ^ 3 * p 1]

lemma oldC_newC (s : 𝕜) (p : Fin 3 → 𝕜) : oldC s (newC s p) = p := by
  ext i; fin_cases i <;> simp [oldC, newC]
  ring

lemma newC_add (s : 𝕜) (p q : Fin 3 → 𝕜) : newC s (p + q) = newC s p + newC s q := by
  ext i; fin_cases i <;> simp [newC] <;> ring

lemma newC_sub (s : 𝕜) (p q : Fin 3 → 𝕜) : newC s (p - q) = newC s p - newC s q := by
  ext i; fin_cases i <;> simp [newC] <;> ring

lemma newC_smul (s t : 𝕜) (p : Fin 3 → 𝕜) : newC s (t • p) = t • newC s p := by
  ext i; fin_cases i <;> simp [newC] <;> ring

lemma vec3_ext {x y : Fin 3 → 𝕜} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Substitution `P ↦ P ∘ oldC s`. -/
noncomputable def shear (s : 𝕜) : MvPolynomial (Fin 3) 𝕜 →ₐ[𝕜] MvPolynomial (Fin 3) 𝕜 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C s * MvPolynomial.X 0,
    MvPolynomial.X 2 + MvPolynomial.C s ^ 2 * MvPolynomial.X 0 -
      MvPolynomial.C s ^ 3 * MvPolynomial.X 1]

/-- Substitution `P ↦ P ∘ newC s`. -/
noncomputable def unshear (s : 𝕜) : MvPolynomial (Fin 3) 𝕜 →ₐ[𝕜] MvPolynomial (Fin 3) 𝕜 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C s * MvPolynomial.X 0,
    MvPolynomial.X 2 - (MvPolynomial.C s ^ 2 + MvPolynomial.C s ^ 4) * MvPolynomial.X 0 +
      MvPolynomial.C s ^ 3 * MvPolynomial.X 1]

lemma eval_shear (s : 𝕜) (P : MvPolynomial (Fin 3) 𝕜) (q : Fin 3 → 𝕜) :
    MvPolynomial.eval q (shear s P) = MvPolynomial.eval (oldC s q) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shear]
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.eval_X]
    rw [shear, MvPolynomial.aeval_X]
    fin_cases i <;> simp [oldC]

/-- The shear as an algebra isomorphism. -/
noncomputable def shearEquiv (s : 𝕜) : MvPolynomial (Fin 3) 𝕜 ≃ₐ[𝕜] MvPolynomial (Fin 3) 𝕜 :=
  AlgEquiv.ofAlgHom (shear s) (unshear s)
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [shear, unshear]
      ring)
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [shear, unshear]
      ring)

lemma shearEquiv_apply (s : 𝕜) (P : MvPolynomial (Fin 3) 𝕜) : shearEquiv s P = shear s P := rfl

lemma totalDegree_C_mul_X_le (c : 𝕜) (j : Fin 3) :
    (MvPolynomial.C c * MvPolynomial.X j : MvPolynomial (Fin 3) 𝕜).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

lemma totalDegree_C_pow_mul_X_le (c : 𝕜) (k : ℕ) (j : Fin 3) :
    (MvPolynomial.C c ^ k * MvPolynomial.X j : MvPolynomial (Fin 3) 𝕜).totalDegree ≤ 1 := by
  rw [← map_pow]
  exact totalDegree_C_mul_X_le _ _

/-- Substituting polynomials of degree `≤ 1` does not raise the total degree. -/
lemma totalDegree_aeval_le_of_le_one {σ : Type*} (f : σ → MvPolynomial σ 𝕜)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ 𝕜) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc s i * (f i).totalDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = s i := mul_one _

lemma totalDegree_shear_le (s : 𝕜) (P : MvPolynomial (Fin 3) 𝕜) :
    (shear s P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_aeval_le_of_le_one _ (fun i => ?_) P
  fin_cases i
  · exact (MvPolynomial.totalDegree_X _).le
  · show (MvPolynomial.X 1 + MvPolynomial.C s * MvPolynomial.X 0 :
      MvPolynomial (Fin 3) 𝕜).totalDegree ≤ 1
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X _).le (totalDegree_C_mul_X_le _ _))
  · show (MvPolynomial.X 2 + MvPolynomial.C s ^ 2 * MvPolynomial.X 0 -
      MvPolynomial.C s ^ 3 * MvPolynomial.X 1 : MvPolynomial (Fin 3) 𝕜).totalDegree ≤ 1
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (totalDegree_C_pow_mul_X_le _ _ _))
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X _).le (totalDegree_C_pow_mul_X_le _ _ _))

/-! ### Genericity polynomials in the shear parameter -/

/-- `(newC s u) 2` as a polynomial in `s`. -/
noncomputable def wPoly (u : Fin 3 → 𝕜) : 𝕜[X] :=
  C (u 2) + C (u 1) * X ^ 3 - C (u 0) * X ^ 2 - C (u 0) * X ^ 4

lemma eval_wPoly (u : Fin 3 → 𝕜) (s : 𝕜) : (wPoly u).eval s = newC s u 2 := by
  simp [wPoly, newC]; ring

lemma wPoly_ne_zero {u : Fin 3 → 𝕜} (hu : u ≠ 0) : wPoly u ≠ 0 := by
  intro h
  apply hu
  have h0 := congrArg (Polynomial.coeff · 0) h
  have h2 := congrArg (Polynomial.coeff · 2) h
  have h3 := congrArg (Polynomial.coeff · 3) h
  simp [wPoly, Polynomial.coeff_X_pow, Polynomial.coeff_C] at h0 h2 h3
  ext i; fin_cases i <;> simp [h0, h2, h3]

/-- Cross product in `𝕜³`. -/
def cross3 (u w : Fin 3 → 𝕜) : Fin 3 → 𝕜 :=
  ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

/-- `cross3 u w · (1, s, s²)`. -/
noncomputable def crossPoly (u w : Fin 3 → 𝕜) : 𝕜[X] :=
  C (cross3 u w 0) + C (cross3 u w 1) * X + C (cross3 u w 2) * X ^ 2

lemma eval_crossPoly (u w : Fin 3 → 𝕜) (s : 𝕜) :
    (crossPoly u w).eval s = newC s u 1 * newC s w 2 - newC s u 2 * newC s w 1 := by
  simp [crossPoly, cross3, newC]; ring

lemma crossPoly_ne_zero {u w : Fin 3 → 𝕜} (h : cross3 u w ≠ 0) : crossPoly u w ≠ 0 := by
  intro h0
  apply h
  have e0 := congrArg (Polynomial.coeff · 0) h0
  have e1 := congrArg (Polynomial.coeff · 1) h0
  have e2 := congrArg (Polynomial.coeff · 2) h0
  simp [crossPoly, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X] at e0 e1 e2
  exact vec3_ext e0 e1 e2

lemma exists_smul_of_cross3_eq_zero {u w : Fin 3 → 𝕜} (hu : u ≠ 0) (h : cross3 u w = 0) :
    ∃ μ : 𝕜, w = μ • u := by
  have h0 : u 1 * w 2 - u 2 * w 1 = 0 := congrFun h 0
  have h1 : u 2 * w 0 - u 0 * w 2 = 0 := congrFun h 1
  have h2 : u 0 * w 1 - u 1 * w 0 = 0 := congrFun h 2
  by_cases hk0 : u 0 ≠ 0
  · refine ⟨w 0 / u 0, vec3_ext ?_ ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul] <;>
      rw [div_mul_eq_mul_div, eq_div_iff hk0]
    · linear_combination h2
    · linear_combination -h1
  by_cases hk1 : u 1 ≠ 0
  · refine ⟨w 1 / u 1, vec3_ext ?_ ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul] <;>
      rw [div_mul_eq_mul_div, eq_div_iff hk1]
    · linear_combination -h2
    · linear_combination h0
  have hk2 : u 2 ≠ 0 := by
    intro h3
    push Not at hk0 hk1
    exact hu (vec3_ext (by simpa using hk0) (by simpa using hk1) (by simpa using h3))
  refine ⟨w 2 / u 2, vec3_ext ?_ ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hk2]
  · linear_combination h1
  · linear_combination -h0

/-- Parallel lines with a common normal plane through both base points coincide. -/
lemma line_eq_of_cross3 {a u a' u' : Fin 3 → 𝕜} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h1 : cross3 u u' = 0) (h2 : cross3 u (a' - a) = 0) : line a u = line a' u' := by
  obtain ⟨l, hl⟩ := exists_smul_of_cross3_eq_zero hu h1
  obtain ⟨m, hm⟩ := exists_smul_of_cross3_eq_zero hu h2
  have hl0 : l ≠ 0 := by rintro rfl; exact hu' (by rw [hl, zero_smul])
  have ha' : a' = a + m • u := by rw [← hm]; abel
  ext x
  simp only [mem_line]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t - m) / l, ?_⟩
    rw [ha', hl, smul_smul, div_mul_cancel₀ _ hl0, add_assoc, ← add_smul,
      show m + (t - m) = t by ring]
  · rintro ⟨t, rfl⟩
    refine ⟨m + t * l, ?_⟩
    rw [ha', hl, smul_smul, add_assoc, ← add_smul]

/-! ### The slice coordinate of a line -/

/-- For the line `a + t • v`, the first plane coordinate of its point with shear coordinate
`q₂ = c`. -/
noncomputable def xcoord (s : 𝕜) (a v : Fin 3 → 𝕜) (c : 𝕜) : 𝕜 :=
  newC s a 1 + (c - newC s a 2) / newC s v 2 * newC s v 1

lemma newC_line_point (s : 𝕜) (a v : Fin 3 → 𝕜) (hv : newC s v 2 ≠ 0) (c t : 𝕜)
    (ht : t = (c - newC s a 2) / newC s v 2) :
    newC s (a + t • v) = ![newC s (a + t • v) 0, xcoord s a v c, c] := by
  have h1 : newC s (a + t • v) 1 = xcoord s a v c := by
    rw [newC_add, newC_smul, ht]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, xcoord]
  have h2 : newC s (a + t • v) 2 = c := by
    rw [newC_add, newC_smul, ht]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hv]
    ring
  exact vec3_ext rfl h1 h2

lemma xcoord_eq (s : 𝕜) (a v : Fin 3 → 𝕜) (_hv : newC s v 2 ≠ 0) (c : 𝕜) :
    xcoord s a v c = (newC s a 1 - newC s a 2 * (newC s v 1 / newC s v 2)) +
      (newC s v 1 / newC s v 2) * c := by
  unfold xcoord
  ring

lemma finite_eq_affine {α β α' β' : 𝕜} (h : α ≠ α' ∨ β ≠ β') :
    {c : 𝕜 | α + β * c = α' + β' * c}.Finite := by
  by_cases hβ : β = β'
  · have hα : α ≠ α' := h.resolve_right (not_not.mpr hβ)
    convert Set.finite_empty
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hc
    apply hα
    rw [hβ] at hc
    linear_combination hc
  · refine (Set.finite_singleton ((α' - α) / (β - β'))).subset fun c hc => ?_
    simp only [Set.mem_ofPred_eq] at hc
    simp only [Set.mem_singleton_iff]
    rw [eq_div_iff (sub_ne_zero.mpr hβ)]
    linear_combination hc

lemma affine_ne {p W p' W' : Fin 3 → 𝕜} (hW : W 2 ≠ 0) (hW' : W' 2 ≠ 0)
    (h : W 1 * W' 2 - W 2 * W' 1 ≠ 0 ∨ W 1 * (p' 2 - p 2) - W 2 * (p' 1 - p 1) ≠ 0) :
    (p 1 - p 2 * (W 1 / W 2)) ≠ (p' 1 - p' 2 * (W' 1 / W' 2)) ∨ W 1 / W 2 ≠ W' 1 / W' 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨hα, hβ⟩ := hc
  have hβ' : W 1 * W' 2 - W 2 * W' 1 = 0 := by
    have := hβ
    rw [div_eq_div_iff hW hW'] at this
    linear_combination this
  rcases h with h | h
  · exact h hβ'
  · apply h
    rw [← hβ] at hα
    have hinv : W 2 * (W 2)⁻¹ = 1 := mul_inv_cancel₀ hW
    simp only [div_eq_mul_inv] at hα
    linear_combination W 2 * hα - W 1 * (p' 2 - p 2) * hinv

/-! ### L3 -/

section CharZero

variable [CharZero 𝕜]

/-- L3 (Bezout for lines): two relatively prime polynomials have at most `(deg P + deg Q)²`
common lines. -/
theorem card_common_lines_leK {P Q : MvPolynomial (Fin 3) 𝕜} (hPQ : IsRelPrime P Q)
    (ℒ : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜)))
    (hℒ : ∀ L ∈ ℒ, IsLineK L ∧ (L : Set (Fin 3 → 𝕜)) ⊆ zeroSet P ∩ zeroSet Q) :
    ℒ.card ≤ (P.totalDegree + Q.totalDegree) ^ 2 := by
  classical
  have hex : ∀ L ∈ ℒ, ∃ av : (Fin 3 → 𝕜) × (Fin 3 → 𝕜),
      av.2 ≠ 0 ∧ (L : Set (Fin 3 → 𝕜)) = line av.1 av.2 := fun L hL => by
    obtain ⟨a, v, hv, h⟩ := IsLineK.exists_eq_line (hℒ L hL).1
    exact ⟨(a, v), hv, h⟩
  choose! av hav0 havL using hex
  -- certificate polynomial for a pair of lines
  let cert : AffineSubspace 𝕜 (Fin 3 → 𝕜) → AffineSubspace 𝕜 (Fin 3 → 𝕜) → 𝕜[X] := fun L L' =>
    if cross3 (av L).2 (av L').2 ≠ 0 then crossPoly (av L).2 (av L').2
    else crossPoly (av L).2 ((av L').1 - (av L).1)
  have hcert0 : ∀ L ∈ ℒ, ∀ L' ∈ ℒ, L ≠ L' → cert L L' ≠ 0 := by
    intro L hL L' hL' hne
    simp only [cert]
    split_ifs with h
    · exact crossPoly_ne_zero h
    · refine crossPoly_ne_zero fun h2 => hne ?_
      push Not at h
      apply SetLike.coe_injective
      rw [havL L hL, havL L' hL']
      exact line_eq_of_cross3 (hav0 L hL) (hav0 L' hL') h h2
  -- step 1: the shear parameter
  let badS : Finset 𝕜 := ℒ.biUnion (fun L => (wPoly (av L).2).roots.toFinset) ∪
    (ℒ ×ˢ ℒ).biUnion (fun LL => if LL.1 = LL.2 then ∅ else (cert LL.1 LL.2).roots.toFinset)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset badS
  have hW : ∀ L ∈ ℒ, newC s (av L).2 2 ≠ 0 := by
    intro L hL h0
    apply hs
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨L, hL, ?_⟩)
    show s ∈ (wPoly (av L).2).roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (wPoly_ne_zero (hav0 L hL)),
      Polynomial.IsRoot.def, eval_wPoly, h0]
  have hcert : ∀ L ∈ ℒ, ∀ L' ∈ ℒ, L ≠ L' → (cert L L').eval s ≠ 0 := by
    intro L hL L' hL' hne h0
    apply hs
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(L, L'), Finset.mem_product.mpr
      ⟨hL, hL'⟩, ?_⟩)
    show s ∈ (if L = L' then ∅ else (cert L L').roots.toFinset)
    simp only [hne, ↓reduceIte]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hcert0 L hL L' hL' hne),
      Polynomial.IsRoot.def, h0]
  -- step 2: the eliminant
  set R := elim (shear s P) (shear s Q) with hRdef
  have hR0 : R ≠ 0 := elim_ne_zero (by
    have := isRelPrime_map_algEquiv (shearEquiv s) hPQ
    simpa only [shearEquiv_apply] using this)
  have hRdeg : R.totalDegree ≤ (P.totalDegree + Q.totalDegree) ^ 2 := by
    refine (totalDegree_elim_le _ _).trans ?_
    have := totalDegree_shear_le s P
    have := totalDegree_shear_le s Q
    gcongr
  have hRvan : ∀ L ∈ ℒ, ∀ c : 𝕜,
      MvPolynomial.eval ![xcoord s (av L).1 (av L).2 c, c] R = 0 := by
    intro L hL c
    obtain ⟨t, ht⟩ : ∃ t, t = (c - newC s (av L).1 2) / newC s (av L).2 2 := ⟨_, rfl⟩
    have hp : (av L).1 + t • (av L).2 ∈ zeroSet P ∩ zeroSet Q := by
      refine (hℒ L hL).2 ?_
      show (av L).1 + t • (av L).2 ∈ (L : Set (Fin 3 → 𝕜))
      rw [havL L hL]
      exact ⟨t, rfl⟩
    have hq := newC_line_point s (av L).1 (av L).2 (hW L hL) c t ht
    have hP' : MvPolynomial.eval (Fin.cons (newC s ((av L).1 + t • (av L).2) 0)
        ![xcoord s (av L).1 (av L).2 c, c]) (shear s P) = 0 := by
      rw [eval_shear]
      change MvPolynomial.eval (oldC s ![newC s ((av L).1 + t • (av L).2) 0,
        xcoord s (av L).1 (av L).2 c, c]) P = 0
      rw [← hq, oldC_newC]
      exact hp.1
    have hQ' : MvPolynomial.eval (Fin.cons (newC s ((av L).1 + t • (av L).2) 0)
        ![xcoord s (av L).1 (av L).2 c, c]) (shear s Q) = 0 := by
      rw [eval_shear]
      change MvPolynomial.eval (oldC s ![newC s ((av L).1 + t • (av L).2) 0,
        xcoord s (av L).1 (av L).2 c, c]) Q = 0
      rw [← hq, oldC_newC]
      exact hp.2
    exact eval_elim_eq_zero _ _ hP' hQ'
  -- step 3: the slice
  set F₂ := MvPolynomial.finSuccEquiv 𝕜 1 R with hF₂def
  have hF₂ : F₂ ≠ 0 := fun h => hR0 ((MvPolynomial.finSuccEquiv 𝕜 1).injective
    (by rw [← hF₂def, h, map_zero]))
  have hℓ : F₂.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF₂
  have hfin1 : {c : 𝕜 | MvPolynomial.eval ![c] F₂.leadingCoeff = 0}.Finite := by
    by_contra hinf
    apply hℓ
    refine MvPolynomial.funext_set (fun _ => {c : 𝕜 | MvPolynomial.eval ![c] F₂.leadingCoeff = 0})
      (fun _ => hinf) fun x hx => ?_
    have hx0 : x = ![x 0] := by ext i; fin_cases i; rfl
    have := hx 0 (Set.mem_univ _)
    rw [hx0, map_zero]
    exact this
  have hfin2 : ∀ L ∈ ℒ, ∀ L' ∈ ℒ, L ≠ L' →
      {c : 𝕜 | xcoord s (av L).1 (av L).2 c = xcoord s (av L').1 (av L').2 c}.Finite := by
    intro L hL L' hL' hne
    have hset : {c : 𝕜 | xcoord s (av L).1 (av L).2 c = xcoord s (av L').1 (av L').2 c} =
        {c : 𝕜 | (newC s (av L).1 1 - newC s (av L).1 2 * (newC s (av L).2 1 / newC s (av L).2 2)) +
          (newC s (av L).2 1 / newC s (av L).2 2) * c =
          (newC s (av L').1 1 - newC s (av L').1 2 * (newC s (av L').2 1 / newC s (av L').2 2)) +
          (newC s (av L').2 1 / newC s (av L').2 2) * c} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      rw [xcoord_eq s _ _ (hW L hL), xcoord_eq s _ _ (hW L' hL')]
    rw [hset]
    refine finite_eq_affine (affine_ne (hW L hL) (hW L' hL') ?_)
    have hc := hcert L hL L' hL' hne
    simp only [cert] at hc
    split_ifs at hc with h
    · left
      rw [eval_crossPoly] at hc
      exact hc
    · right
      rw [eval_crossPoly, newC_sub] at hc
      simpa using hc
  have hfin : ({c : 𝕜 | MvPolynomial.eval ![c] F₂.leadingCoeff = 0} ∪
      ⋃ LL ∈ (((ℒ ×ˢ ℒ).filter (fun LL => LL.1 ≠ LL.2) : Finset _) :
        Set (AffineSubspace 𝕜 (Fin 3 → 𝕜) × AffineSubspace 𝕜 (Fin 3 → 𝕜))),
        {c : 𝕜 | xcoord s (av LL.1).1 (av LL.1).2 c = xcoord s (av LL.2).1 (av LL.2).2 c}).Finite :=
    hfin1.union (Set.Finite.biUnion (Finset.finite_toSet _) fun LL hLL => by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hLL
      exact hfin2 _ hLL.1.1 _ hLL.1.2 hLL.2)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset hfin.toFinset
  rw [Set.Finite.mem_toFinset] at hc
  have hc1 : MvPolynomial.eval ![c] F₂.leadingCoeff ≠ 0 := fun h => hc (Or.inl h)
  have hinj : Set.InjOn (fun L => xcoord s (av L).1 (av L).2 c) ℒ := by
    intro L hL L' hL' hxx
    by_contra hne
    apply hc
    refine Or.inr (Set.mem_biUnion (x := (L, L')) ?_ hxx)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hL, hL'⟩, hne⟩
  -- the univariate slice polynomial
  set r : 𝕜[X] := F₂.map (MvPolynomial.eval ![c]) with hr
  have hr0 : r ≠ 0 := by
    intro h0
    apply hc1
    have := congrArg (Polynomial.coeff · F₂.natDegree) h0
    simpa [hr, Polynomial.coeff_map] using this
  have hrdeg : r.natDegree ≤ R.totalDegree := by
    refine (Polynomial.natDegree_map_le).trans ?_
    rw [hF₂def, MvPolynomial.natDegree_finSuccEquiv]
    exact MvPolynomial.degreeOf_le_totalDegree _ _
  have hroot : ∀ L ∈ ℒ, r.eval (xcoord s (av L).1 (av L).2 c) = 0 := by
    intro L hL
    have := hRvan L hL c
    rw [show (![xcoord s (av L).1 (av L).2 c, c] : Fin 2 → 𝕜) =
      Fin.cons (xcoord s (av L).1 (av L).2 c) ![c] from rfl,
      MvPolynomial.eval_eq_eval_mv_eval'] at this
    exact this
  calc ℒ.card = (ℒ.image fun L => xcoord s (av L).1 (av L).2 c).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ r.natDegree := by
        by_contra hlt
        push Not at hlt
        exact hr0 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' r _
          (fun x hx => by
            obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
            exact hroot L hL) hlt)
    _ ≤ R.totalDegree := hrdeg
    _ ≤ _ := hRdeg

/-- L3 for an irreducible `P` not dividing `Q` (the form used in L10). -/
theorem card_common_lines_le_of_irreducibleK {P Q : MvPolynomial (Fin 3) 𝕜} (hP : Irreducible P)
    (hPQ : ¬ P ∣ Q) (ℒ : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜)))
    (hℒ : ∀ L ∈ ℒ, IsLineK L ∧ (L : Set (Fin 3 → 𝕜)) ⊆ zeroSet P ∩ zeroSet Q) :
    ℒ.card ≤ (P.totalDegree + Q.totalDegree) ^ 2 :=
  card_common_lines_leK (hP.isRelPrime_iff_not_dvd.mpr hPQ) ℒ hℒ

end CharZero

/-- L3 over `ℝ`. -/
theorem card_common_lines_le {P Q : MvPolynomial (Fin 3) ℝ} (hPQ : IsRelPrime P Q)
    (ℒ : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hℒ : ∀ L ∈ ℒ, IsLine3D L ∧ (L : Set (Fin 3 → ℝ)) ⊆ zeroSet P ∩ zeroSet Q) :
    ℒ.card ≤ (P.totalDegree + Q.totalDegree) ^ 2 :=
  card_common_lines_leK hPQ ℒ hℒ

/-- L3 over `ℝ` for an irreducible `P` not dividing `Q`. -/
theorem card_common_lines_le_of_irreducible {P Q : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P)
    (hPQ : ¬ P ∣ Q) (ℒ : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hℒ : ∀ L ∈ ℒ, IsLine3D L ∧ (L : Set (Fin 3 → ℝ)) ⊆ zeroSet P ∩ zeroSet Q) :
    ℒ.card ≤ (P.totalDegree + Q.totalDegree) ^ 2 :=
  card_common_lines_le_of_irreducibleK hP hPQ ℒ hℒ

end Erdos655.CPS
