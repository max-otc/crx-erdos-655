module

public import Erdos655.CPS.Lines

@[expose] public section

/-!
# CPS L2: parameter counting

Over a field `𝕜` (`CharZero` for the line form). There are `Nat.choose (D + 3) 3` monomials of
total degree at most `D` in three variables.
Therefore a nonzero polynomial of degree at most `D` vanishes on any set of fewer than
`Nat.choose (D + 3) 3` points, and on any family of lines `ℒ` with
`ℒ.card * (D + 1) < Nat.choose (D + 3) 3` (L1 on `D + 1` points of each line).
-/

open Polynomial

namespace Erdos655.CPS

variable {𝕜 : Type*} [Field 𝕜]

/-- `6 * choose (D + 3) 3 = (D + 1) (D + 2) (D + 3)`. -/
lemma choose_three_mul (D : ℕ) : 6 * Nat.choose (D + 3) 3 = (D + 1) * (D + 2) * (D + 3) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ D + 3 by omega)
  rw [show D + 3 - 3 = D by omega] at h
  have hf : (D + 3).factorial = (D + 3) * (D + 2) * (D + 1) * D.factorial := by
    rw [show D + 3 = (D + 2) + 1 by omega, Nat.factorial_succ, show D + 2 = (D + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hf, show (3 : ℕ).factorial = 6 by rfl] at h
  have hpos : 0 < D.factorial := Nat.factorial_pos D
  have : 6 * Nat.choose (D + 3) 3 * D.factorial = (D + 1) * (D + 2) * (D + 3) * D.factorial := by
    calc 6 * Nat.choose (D + 3) 3 * D.factorial = Nat.choose (D + 3) 3 * 6 * D.factorial := by ring
      _ = (D + 3) * (D + 2) * (D + 1) * D.factorial := h
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos this

/-- Monomial of total degree `≤ D` in three variables from a multiset of size `D` on `Fin 4`. -/
noncomputable def symToMono (D : ℕ) (s : Sym (Fin 4) D) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (s : Multiset (Fin 4)).count (Fin.castSucc i)

lemma sum_count_sym {D : ℕ} (s : Sym (Fin 4) D) :
    ∑ j : Fin 4, (s : Multiset (Fin 4)).count j = D := by
  rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)]
  exact s.2

lemma symToMono_injective (D : ℕ) : Function.Injective (symToMono D) := by
  intro s t h
  have hc : ∀ i : Fin 3,
      (s : Multiset (Fin 4)).count i.castSucc = (t : Multiset (Fin 4)).count i.castSucc := by
    intro i
    have := congrArg (fun f : Fin 3 →₀ ℕ => f i) h
    simpa [symToMono] using this
  have hs := sum_count_sym s
  have ht := sum_count_sym t
  rw [Fin.sum_univ_castSucc] at hs ht
  rw [Finset.sum_congr rfl (fun i _ => hc i)] at hs
  apply Sym.coe_injective
  ext j
  induction j using Fin.lastCases with
  | last => omega
  | cast i => exact hc i

lemma symToMono_degree_le {D : ℕ} (s : Sym (Fin 4) D) :
    ((symToMono D s).sum fun _ e => e) ≤ D := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hs := sum_count_sym s
  rw [Fin.sum_univ_castSucc] at hs
  have h : ∀ i : Fin 3, symToMono D s i = (s : Multiset (Fin 4)).count i.castSucc := fun i => by
    simp [symToMono]
  simp only [h]
  omega

/-- A set of `choose (D + 3) 3` monomials of total degree at most `D` in three variables. -/
lemma exists_monomials (D : ℕ) : ∃ T : Finset (Fin 3 →₀ ℕ), T.card = Nat.choose (D + 3) 3 ∧
    ∀ s ∈ T, (s.sum fun _ e => e) ≤ D := by
  classical
  refine ⟨Finset.univ.image (symToMono D), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (symToMono_injective D), Finset.card_univ,
      Sym.card_sym_eq_choose, Fintype.card_fin, show 4 + D - 1 = D + 3 by omega]
    exact Nat.choose_symm_add
  · intro m hm
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hm
    exact symToMono_degree_le s

/-- L2 (points): a nonzero polynomial of degree `≤ D` vanishes on any set of fewer than
`choose (D + 3) 3` points. -/
theorem exists_poly_vanishing_points (D : ℕ) (S : Finset (Fin 3 → 𝕜))
    (hS : S.card < Nat.choose (D + 3) 3) :
    ∃ P : MvPolynomial (Fin 3) 𝕜, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ x ∈ S, MvPolynomial.eval x P = 0 := by
  classical
  obtain ⟨T, hTc, hTd⟩ := exists_monomials D
  let f : T → (S → 𝕜) := fun m x =>
    MvPolynomial.eval (x : Fin 3 → 𝕜) (MvPolynomial.monomial (m : Fin 3 →₀ ℕ) (1 : 𝕜))
  have hli : ¬ LinearIndependent 𝕜 f := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨∑ m : T, MvPolynomial.monomial (m : Fin 3 →₀ ℕ) (g m), ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun p : MvPolynomial (Fin 3) 𝕜 => p.coeff (i : Fin 3 →₀ ℕ)) h0
    simp only [MvPolynomial.coeff_sum] at this
    rw [Finset.sum_eq_single i] at this
    · simp [MvPolynomial.coeff_monomial] at this
      exact hi this
    · intro b _ hb
      rw [MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h) hb
    · intro h
      exact absurd (Finset.mem_univ i) h
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (hTd m m.2)
  · intro x hx
    have := congrFun hg ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f] at this
    rw [map_sum, ← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [MvPolynomial.eval_monomial]

section CharZero

variable [CharZero 𝕜]

/-- L2 (lines, parametrised): a nonzero polynomial of degree `≤ D` contains any family of lines
`ℒ` with `ℒ.card * (D + 1) < choose (D + 3) 3`. -/
theorem exists_poly_vanishing_lines (D : ℕ) (ℒ : Finset ((Fin 3 → 𝕜) × (Fin 3 → 𝕜)))
    (h : ℒ.card * (D + 1) < Nat.choose (D + 3) 3) :
    ∃ P : MvPolynomial (Fin 3) 𝕜, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ av ∈ ℒ, line av.1 av.2 ⊆ zeroSet P := by
  classical
  let pts : (Fin 3 → 𝕜) × (Fin 3 → 𝕜) → Finset (Fin 3 → 𝕜) := fun av =>
    (Finset.range (D + 1)).image fun k : ℕ => av.1 + (k : 𝕜) • av.2
  have hcard : (ℒ.biUnion pts).card < Nat.choose (D + 3) 3 := by
    refine lt_of_le_of_lt Finset.card_biUnion_le (lt_of_le_of_lt ?_ h)
    refine (Finset.sum_le_sum fun av _ =>
      (Finset.card_image_le.trans (Finset.card_range (D + 1)).le)).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨P, hP0, hPd, hPv⟩ := exists_poly_vanishing_points D (ℒ.biUnion pts) hcard
  refine ⟨P, hP0, hPd, fun av hav => ?_⟩
  refine line_subset_of_card ((Finset.range (D + 1)).image fun k : ℕ => (k : 𝕜)) ?_ ?_
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    exact hPv _ (Finset.mem_biUnion.mpr ⟨av, hav, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩)

/-- L2 (lines, `IsLineK` form). -/
theorem exists_poly_vanishing_affineLinesK (D : ℕ) (ℒ : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜)))
    (hℒ : ∀ L ∈ ℒ, IsLineK L) (h : ℒ.card * (D + 1) < Nat.choose (D + 3) 3) :
    ∃ P : MvPolynomial (Fin 3) 𝕜, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ L ∈ ℒ, (L : Set (Fin 3 → 𝕜)) ⊆ zeroSet P := by
  classical
  have hex : ∀ L ∈ ℒ, ∃ av : (Fin 3 → 𝕜) × (Fin 3 → 𝕜),
      (L : Set (Fin 3 → 𝕜)) = line av.1 av.2 := fun L hL => by
    obtain ⟨a, v, -, hav⟩ := IsLineK.exists_eq_line (hℒ L hL)
    exact ⟨(a, v), hav⟩
  choose! φ hφ using hex
  obtain ⟨P, hP0, hPd, hPv⟩ := exists_poly_vanishing_lines D (ℒ.image φ)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ Finset.card_image_le) h)
  exact ⟨P, hP0, hPd, fun L hL => by
    rw [hφ L hL]; exact hPv _ (Finset.mem_image_of_mem _ hL)⟩

end CharZero

/-- L2 (lines, `IsLine3D` form). -/
theorem exists_poly_vanishing_affineLines (D : ℕ) (ℒ : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hℒ : ∀ L ∈ ℒ, IsLine3D L) (h : ℒ.card * (D + 1) < Nat.choose (D + 3) 3) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ L ∈ ℒ, (L : Set (Fin 3 → ℝ)) ⊆ zeroSet P :=
  exists_poly_vanishing_affineLinesK D ℒ hℒ h

end Erdos655.CPS
