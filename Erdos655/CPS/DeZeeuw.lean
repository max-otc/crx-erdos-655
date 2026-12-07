module

public import Erdos655.CPS.Induct
public import Erdos655.MP.PRNRW

@[expose] public section

/-!
# CPSC: de Zeeuw's reduction, `BipartiteBound 𝕜 → RudnevBound 𝕜`

de Zeeuw, *A short proof of Rudnev's point–plane incidence bound* (arXiv:1612.02719), with the
quadric step replaced by a coefficient comparison (blueprint §5, referee items 2 and 3).

* Z1 `exists_normal`: a plane is `{x | n·x = c}` with `n ≠ 0`.
* Z2 `card_two_planes_le`: two distinct planes share at most `k` points of `P`.
* Z3 `exists_generic`: a Taylor shift `x ↦ (x₀ + s x₁ + s² x₂, x₁ + 2 s x₂, x₂)` and a translation
  `(r, r², 0)` make the coordinates generic; `s` and `r` avoid the roots of finitely many nonzero
  quadratics.
* Z4 `philine`, `psiline`: a point `p` (with `p₀ ≠ 0`) goes to the line
  `{(t, p₁/p₀, -t/p₀ + p₂/p₀)}`, a plane `n·x = c` (with `n₂ ≠ 0`) to the line
  `{(c/n₂, t, -(n₁/n₂) t - n₀/n₂)}`; they meet iff `n·p = c` (`meet_iff`, `meet_eq_iff`).
* Z5 `quadric_good`: in the zero set of a nonzero `q` of degree `≤ 2`, all but at most two of the
  point lines meet every plane line of `Z q`.
* Z6 `core_bound`: `QuadSep` with `s = k + 3`, `t = 2`, then `BipartiteBound`.
* Z7 `rudnevBound_of_bipartite`: `C = 200006`.
-/

open Finset

namespace Erdos655.CPS

open scoped Classical

section DeZeeuw

/-! ### Vectors in `𝕜³` -/

@[simp] lemma dz_vec0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
@[simp] lemma dz_vec1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] lemma dz_vec2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

lemma dz_vec3_ext {α : Type*} {a b : Fin 3 → α} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h2 : a 2 = b 2) : a = b := by
  funext i
  fin_cases i
  exacts [h0, h1, h2]

variable {𝕜 : Type*} [Field 𝕜]

/-! ### Z1: normal form of a plane -/

/-- Z1: a plane `q` (direction of `finrank 2`) is `{x | n₀ x₀ + n₁ x₁ + n₂ x₂ = c}` with `n ≠ 0`. -/
theorem exists_normal {q : AffineSubspace 𝕜 (Fin 3 → 𝕜)}
    (hq : Module.finrank 𝕜 q.direction = 2) :
    ∃ n : Fin 3 → 𝕜, n ≠ 0 ∧ ∃ c : 𝕜, ∀ x : Fin 3 → 𝕜,
      x ∈ q ↔ n 0 * x 0 + n 1 * x 1 + n 2 * x 2 = c := by
  obtain ⟨x₀, hx₀⟩ : (q : Set (Fin 3 → 𝕜)).Nonempty := by
    rw [AffineSubspace.nonempty_iff_ne_bot]
    rintro rfl
    rw [AffineSubspace.direction_bot] at hq
    simp at hq
  have hlt : q.direction < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    rw [h, finrank_top, Module.finrank_fin_fun] at hq
    norm_num at hq
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hker : LinearMap.ker f = q.direction := by
    refine (eq_of_le_of_not_lt hle fun hlt' => ?_).symm
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt'
    rw [hq] at h1
    have h2 := Submodule.finrank_le (LinearMap.ker f)
    rw [Module.finrank_fin_fun] at h2
    exact hf0 (LinearMap.ker_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)))
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → 𝕜, ∀ i, n i = f (fun j => if i = j then 1 else 0) :=
    ⟨_, fun _ => rfl⟩
  have hfx : ∀ x, f x = n 0 * x 0 + n 1 * x 1 + n 2 * x 2 := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x, Fin.sum_univ_three, ← hn 0, ← hn 1, ← hn 2]
    simp only [smul_eq_mul]
    ring
  refine ⟨n, fun h0 => hf0 (LinearMap.ext fun x => ?_), f x₀, fun x => ?_⟩
  · rw [hfx x, h0]
    simp
  · rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x, ← hker, LinearMap.mem_ker,
      vsub_eq_sub, map_sub, sub_eq_zero, hfx x]

/-! ### Z2: two planes -/

/-- Z2: two distinct planes share at most `k` points of `P` when every line holds at most `k`
points of `P` (`1 ≤ k`). -/
theorem card_two_planes_le {P : Finset (Fin 3 → 𝕜)} {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ L : AffineSubspace 𝕜 (Fin 3 → 𝕜), Module.finrank 𝕜 L.direction = 1 →
      (P.filter (· ∈ L)).card ≤ k)
    {q₁ q₂ : AffineSubspace 𝕜 (Fin 3 → 𝕜)} (h₁ : Module.finrank 𝕜 q₁.direction = 2)
    (h₂ : Module.finrank 𝕜 q₂.direction = 2) (hne : q₁ ≠ q₂) :
    (P.filter fun p => p ∈ q₁ ∧ p ∈ q₂).card ≤ k := by
  rcases (P.filter fun p => p ∈ q₁ ∧ p ∈ q₂).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  obtain ⟨-, hx1, hx2⟩ := mem_filter.mp hx
  have hxA : x ∈ q₁ ⊓ q₂ := (AffineSubspace.mem_inf_iff x q₁ q₂).mpr ⟨hx1, hx2⟩
  have hdir := AffineSubspace.direction_inf_of_mem_inf hxA
  have hdne : q₁.direction ≠ q₂.direction := fun h =>
    hne (AffineSubspace.ext_of_direction_eq h ⟨x, hx1, hx2⟩)
  have hlt : q₁.direction ⊓ q₂.direction < q₁.direction := by
    refine lt_of_le_of_ne inf_le_left fun h => hdne ?_
    have hle : q₁.direction ≤ q₂.direction := by
      rw [← h]
      exact inf_le_right
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [h₁, h₂])
  have hfr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [h₁] at hfr
  have hsub : (P.filter fun p => p ∈ q₁ ∧ p ∈ q₂) ⊆ P.filter (· ∈ q₁ ⊓ q₂) := by
    intro p hp
    obtain ⟨hpP, hp1, hp2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpP, (AffineSubspace.mem_inf_iff p q₁ q₂).mpr ⟨hp1, hp2⟩⟩
  rcases (by omega : Module.finrank 𝕜 ↥(q₁.direction ⊓ q₂.direction) = 0 ∨
      Module.finrank 𝕜 ↥(q₁.direction ⊓ q₂.direction) = 1) with h0 | h1
  · have hbot : q₁.direction ⊓ q₂.direction = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hsing : (P.filter fun p => p ∈ q₁ ∧ p ∈ q₂) ⊆ {x} := by
      intro p hp
      obtain ⟨-, hp1, hp2⟩ := mem_filter.mp hp
      have hpA : p ∈ q₁ ⊓ q₂ := (AffineSubspace.mem_inf_iff p q₁ q₂).mpr ⟨hp1, hp2⟩
      have hv := AffineSubspace.vsub_mem_direction hpA hxA
      rw [hdir, hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
      exact mem_singleton.mpr hv
    exact (card_le_card hsing).trans (by rw [card_singleton]; exact hk1)
  · exact (card_le_card hsub).trans (hk _ (by rw [hdir]; exact h1))

/-! ### Z3: genericity by two univariate quadratic steps -/

/-- The quadratic `a + b X + c X²`. -/
noncomputable def qpoly (a b c : 𝕜) : Polynomial 𝕜 :=
  Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2

lemma eval_qpoly (a b c t : 𝕜) : (qpoly a b c).eval t = a + b * t + c * t ^ 2 := by
  simp [qpoly]

lemma qpoly_ne_zero {a b c : 𝕜} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : qpoly a b c ≠ 0 := by
  intro h0
  have e0 := congrArg (fun f => Polynomial.coeff f 0) h0
  have e1 := congrArg (fun f => Polynomial.coeff f 1) h0
  have e2 := congrArg (fun f => Polynomial.coeff f 2) h0
  simp [qpoly, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at e0 e1 e2
  rcases h with h | h | h
  · exact h e0
  · exact h e1
  · exact h e2

/-- A point of an infinite field off the roots of finitely many nonzero polynomials. -/
lemma exists_eval_ne_zero [Infinite 𝕜] (F : Finset (Polynomial 𝕜)) (hF : ∀ f ∈ F, f ≠ 0) :
    ∃ s : 𝕜, ∀ f ∈ F, f.eval s ≠ 0 := by
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (F.biUnion fun f => f.roots.toFinset)
  refine ⟨s, fun f hf h0 => hs (mem_biUnion.mpr ⟨f, hf, ?_⟩)⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hF f hf), Polynomial.IsRoot.def]
  exact h0

/-- Taylor shift, first coordinate: `p₀ + s p₁ + s² p₂`. -/
def shA (s : 𝕜) (p : Fin 3 → 𝕜) : 𝕜 := p 0 + s * p 1 + s ^ 2 * p 2

/-- Taylor shift, second coordinate: `p₁ + 2 s p₂`. -/
def shB (s : 𝕜) (p : Fin 3 → 𝕜) : 𝕜 := p 1 + 2 * s * p 2

/-- Normal under the shift, second coordinate: `n₁ - s n₀`. -/
def shN₁ (s : 𝕜) (n : Fin 3 → 𝕜) : 𝕜 := n 1 - s * n 0

/-- Normal under the shift, third coordinate: `n₂ - 2 s n₁ + s² n₀`. -/
def shN₂ (s : 𝕜) (n : Fin 3 → 𝕜) : 𝕜 := n 2 - 2 * s * n 1 + s ^ 2 * n 0

/-- Z3: generic coordinates. New point coordinates `X, Y, Z` and plane data `n₀, n₁, n₂, c` with
`X ≠ 0`, distinct `X`, distinct `Y/X` on `P`, `n₂ ≠ 0`, distinct `c/n₂` on `Q`, and the same
incidences. -/
theorem exists_generic [CharZero 𝕜] {ι : Type*} (P : Finset (Fin 3 → 𝕜)) (Q : Finset ι)
    (nv : ι → Fin 3 → 𝕜) (cv : ι → 𝕜) (hnv : ∀ q ∈ Q, nv q ≠ 0)
    (hQ : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ∃ x : Fin 3 → 𝕜,
      ¬ (nv q 0 * x 0 + nv q 1 * x 1 + nv q 2 * x 2 = cv q ↔
        nv q' 0 * x 0 + nv q' 1 * x 1 + nv q' 2 * x 2 = cv q')) :
    ∃ (X Y Z : (Fin 3 → 𝕜) → 𝕜) (n₀ n₁ n₂ c : ι → 𝕜),
      (∀ p ∈ P, X p ≠ 0) ∧ (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → X p ≠ X p') ∧
      (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Y p * X p' ≠ Y p' * X p) ∧ (∀ q ∈ Q, n₂ q ≠ 0) ∧
      (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → c q * n₂ q' ≠ c q' * n₂ q) ∧
      (∀ (p : Fin 3 → 𝕜) (q : ι), (nv q 0 * p 0 + nv q 1 * p 1 + nv q 2 * p 2 = cv q ↔
        n₀ q * X p + n₁ q * Y p + n₂ q * Z p = c q)) := by
  -- step 1: `s` (S1: distinct shifted `x₀`; G2: `n₂ ≠ 0` after the shift)
  obtain ⟨s, hs⟩ := exists_eval_ne_zero
    ((P.offDiag.image fun pp => qpoly (pp.1 0 - pp.2 0) (pp.1 1 - pp.2 1) (pp.1 2 - pp.2 2)) ∪
      Q.image fun q => qpoly (nv q 2) (-2 * nv q 1) (nv q 0)) (by
      intro f hf
      rcases mem_union.mp hf with hf | hf
      · obtain ⟨pp, hpp, rfl⟩ := mem_image.mp hf
        obtain ⟨-, -, hne⟩ := mem_offDiag.mp hpp
        refine qpoly_ne_zero ?_
        by_contra h
        push Not at h
        exact hne (dz_vec3_ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2.1) (sub_eq_zero.mp h.2.2))
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp hf
        refine qpoly_ne_zero ?_
        by_contra h
        push Not at h
        refine hnv q hq (dz_vec3_ext ?_ ?_ ?_)
        · exact h.2.2
        · exact (mul_eq_zero.mp h.2.1).resolve_left (by norm_num)
        · exact h.1)
  have hA : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → shA s p ≠ shA s p' := by
    intro p hp p' hp' hne h
    refine hs _ (mem_union_left _ (mem_image.mpr ⟨(p, p'), mem_offDiag.mpr ⟨hp, hp', hne⟩, rfl⟩))
      ?_
    show Polynomial.eval s (qpoly (p 0 - p' 0) (p 1 - p' 1) (p 2 - p' 2)) = 0
    rw [eval_qpoly]
    unfold shA at h
    linear_combination h
  have hN : ∀ q ∈ Q, shN₂ s (nv q) ≠ 0 := by
    intro q hq h
    refine hs _ (mem_union_right _ (mem_image.mpr ⟨q, hq, rfl⟩)) ?_
    show Polynomial.eval s (qpoly (nv q 2) (-2 * nv q 1) (nv q 0)) = 0
    rw [eval_qpoly]
    unfold shN₂ at h
    linear_combination h
  -- step 2: `r` (G1: `x₀ ≠ 0`; S2: distinct `x₁/x₀`; S3: distinct `c/n₂`)
  obtain ⟨r, hr⟩ := exists_eval_ne_zero
    (((P.image fun p => qpoly (shA s p) 1 0) ∪
      P.offDiag.image fun pp => qpoly (shB s pp.1 * shA s pp.2 - shB s pp.2 * shA s pp.1)
        (shB s pp.1 - shB s pp.2) (shA s pp.2 - shA s pp.1)) ∪
      Q.offDiag.image fun qq => qpoly (cv qq.1 * shN₂ s (nv qq.2) - cv qq.2 * shN₂ s (nv qq.1))
        (nv qq.1 0 * shN₂ s (nv qq.2) - nv qq.2 0 * shN₂ s (nv qq.1))
        (shN₁ s (nv qq.1) * shN₂ s (nv qq.2) - shN₁ s (nv qq.2) * shN₂ s (nv qq.1))) (by
      intro f hf
      rcases mem_union.mp hf with hf | hf
      · rcases mem_union.mp hf with hf | hf
        · obtain ⟨p, -, rfl⟩ := mem_image.mp hf
          exact qpoly_ne_zero (Or.inr (Or.inl one_ne_zero))
        · obtain ⟨pp, hpp, rfl⟩ := mem_image.mp hf
          obtain ⟨hp, hp', hne⟩ := mem_offDiag.mp hpp
          exact qpoly_ne_zero (Or.inr (Or.inr (sub_ne_zero.mpr (hA _ hp' _ hp (Ne.symm hne)))))
      · obtain ⟨qq, hqq, rfl⟩ := mem_image.mp hf
        obtain ⟨hq, hq', hne⟩ := mem_offDiag.mp hqq
        refine qpoly_ne_zero ?_
        by_contra h
        push Not at h
        obtain ⟨e₁, e₂, e₃⟩ := h
        obtain ⟨x, hx⟩ := hQ _ hq _ hq' hne
        apply hx
        have h₂ := hN _ hq
        have h₂' := hN _ hq'
        have key : shN₂ s (nv qq.2) *
              (nv qq.1 0 * x 0 + nv qq.1 1 * x 1 + nv qq.1 2 * x 2 - cv qq.1) =
            shN₂ s (nv qq.1) *
              (nv qq.2 0 * x 0 + nv qq.2 1 * x 1 + nv qq.2 2 * x 2 - cv qq.2) := by
          unfold shN₂ at e₁ e₂ e₃ ⊢
          unfold shN₁ at e₃
          linear_combination (x 0 + s * x 1 + s ^ 2 * x 2) * e₂ + (x 1 + 2 * s * x 2) * e₃ - e₁
        constructor
        · intro h1
          have h0 : shN₂ s (nv qq.1) *
              (nv qq.2 0 * x 0 + nv qq.2 1 * x 1 + nv qq.2 2 * x 2 - cv qq.2) = 0 := by
            rw [← key, h1, sub_self, mul_zero]
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h₂)
        · intro h1
          have h0 : shN₂ s (nv qq.2) *
              (nv qq.1 0 * x 0 + nv qq.1 1 * x 1 + nv qq.1 2 * x 2 - cv qq.1) = 0 := by
            rw [key, h1, sub_self, mul_zero]
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h₂'))
  obtain ⟨X, hX⟩ : ∃ X : (Fin 3 → 𝕜) → 𝕜, ∀ p, X p = shA s p + r := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin 3 → 𝕜) → 𝕜, ∀ p, Y p = shB s p + r ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : (Fin 3 → 𝕜) → 𝕜, ∀ p, Z p = p 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ι → 𝕜, ∀ q, n₀ q = nv q 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ι → 𝕜, ∀ q, n₁ q = shN₁ s (nv q) := ⟨_, fun _ => rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ι → 𝕜, ∀ q, n₂ q = shN₂ s (nv q) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ι → 𝕜, ∀ q, c q = cv q + nv q 0 * r + shN₁ s (nv q) * r ^ 2 :=
    ⟨_, fun _ => rfl⟩
  refine ⟨X, Y, Z, n₀, n₁, n₂, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp h
    rw [hX] at h
    refine hr _ (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩))) ?_
    show Polynomial.eval r (qpoly (shA s p) 1 0) = 0
    rw [eval_qpoly]
    linear_combination h
  · intro p hp p' hp' hne h
    simp only [hX] at h
    exact hA p hp p' hp' hne (by linear_combination h)
  · intro p hp p' hp' hne h
    simp only [hX, hY] at h
    refine hr _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(p, p'), mem_offDiag.mpr ⟨hp, hp', hne⟩, rfl⟩))) ?_
    show Polynomial.eval r (qpoly (shB s p * shA s p' - shB s p' * shA s p)
      (shB s p - shB s p') (shA s p' - shA s p)) = 0
    rw [eval_qpoly]
    linear_combination h
  · intro q hq
    rw [hn₂]
    exact hN q hq
  · intro q hq q' hq' hne h
    simp only [hc, hn₂] at h
    refine hr _ (mem_union_right _
      (mem_image.mpr ⟨(q, q'), mem_offDiag.mpr ⟨hq, hq', hne⟩, rfl⟩)) ?_
    show Polynomial.eval r (qpoly (cv q * shN₂ s (nv q') - cv q' * shN₂ s (nv q))
      (nv q 0 * shN₂ s (nv q') - nv q' 0 * shN₂ s (nv q))
      (shN₁ s (nv q) * shN₂ s (nv q') - shN₁ s (nv q') * shN₂ s (nv q))) = 0
    rw [eval_qpoly]
    linear_combination h
  · intro p q
    simp only [hX, hY, hZ, hn₀, hn₁, hn₂, hc]
    unfold shA shB shN₁ shN₂
    constructor <;> intro h <;> linear_combination h

/-! ### Z4: the two line families -/

/-- The line `{(t, y, u t + w)}`. -/
def philine (y u w : 𝕜) : AffineSubspace 𝕜 (Fin 3 → 𝕜) := lineAS ![0, y, w] ![1, 0, u]

/-- The line `{(x, t, u t + w)}`. -/
def psiline (x u w : 𝕜) : AffineSubspace 𝕜 (Fin 3 → 𝕜) := lineAS ![x, 0, w] ![0, 1, u]

lemma mem_philine {y u w : 𝕜} {p : Fin 3 → 𝕜} :
    p ∈ philine y u w ↔ p 1 = y ∧ p 2 = u * p 0 + w := by
  rw [philine, mem_lineAS]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    have h2 := congrFun ht 2
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dz_vec0, dz_vec1, dz_vec2] at h0 h1 h2
    exact ⟨by linear_combination -h1, by linear_combination -h2 + u * h0⟩
  · rintro ⟨h1, h2⟩
    refine ⟨p 0, dz_vec3_ext ?_ ?_ ?_⟩ <;>
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dz_vec0, dz_vec1, dz_vec2]
    · ring
    · linear_combination -h1
    · linear_combination -h2

lemma mem_psiline {x u w : 𝕜} {p : Fin 3 → 𝕜} :
    p ∈ psiline x u w ↔ p 0 = x ∧ p 2 = u * p 1 + w := by
  rw [psiline, mem_lineAS]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    have h2 := congrFun ht 2
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dz_vec0, dz_vec1, dz_vec2] at h0 h1 h2
    exact ⟨by linear_combination -h0, by linear_combination -h2 + u * h1⟩
  · rintro ⟨h0, h2⟩
    refine ⟨p 1, dz_vec3_ext ?_ ?_ ?_⟩ <;>
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dz_vec0, dz_vec1, dz_vec2]
    · linear_combination -h0
    · ring
    · linear_combination -h2

lemma isLineK_philine (y u w : 𝕜) : IsLineK (philine y u w) :=
  isLineK_lineAS _ fun h => by simpa using congrFun h 0

lemma isLineK_psiline (x u w : 𝕜) : IsLineK (psiline x u w) :=
  isLineK_lineAS _ fun h => by simpa using congrFun h 1

lemma disjoint_philine {y u w y' u' w' : 𝕜} (h : y ≠ y') :
    Disjoint (philine y u w : Set (Fin 3 → 𝕜)) (philine y' u' w') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  exact h ((mem_philine.mp hp).1.symm.trans (mem_philine.mp hp').1)

lemma disjoint_psiline {x u w x' u' w' : 𝕜} (h : x ≠ x') :
    Disjoint (psiline x u w : Set (Fin 3 → 𝕜)) (psiline x' u' w') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  exact h ((mem_psiline.mp hp).1.symm.trans (mem_psiline.mp hp').1)

lemma philine_ne_psiline (y u w x u' w' : 𝕜) : philine y u w ≠ psiline x u' w' := by
  intro h
  have h0 : (![0, y, w] : Fin 3 → 𝕜) ∈ psiline x u' w' := by
    rw [← h]
    exact mem_philine.mpr ⟨rfl, by simp⟩
  have h1 : (![1, y, u + w] : Fin 3 → 𝕜) ∈ psiline x u' w' := by
    rw [← h]
    exact mem_philine.mpr ⟨rfl, by simp⟩
  have e0 := (mem_psiline.mp h0).1
  have e1 := (mem_psiline.mp h1).1
  rw [dz_vec0] at e0 e1
  exact one_ne_zero (e1.trans e0.symm)

/-- Z4: a `philine` and a `psiline` meet iff `u x + w = u' y + w'`. -/
lemma meet_iff {y u w x u' w' : 𝕜} :
    ((philine y u w : Set (Fin 3 → 𝕜)) ∩ psiline x u' w').Nonempty ↔
      u * x + w = u' * y + w' := by
  constructor
  · rintro ⟨p, hp, hq⟩
    obtain ⟨h1, h2⟩ := mem_philine.mp hp
    obtain ⟨h0', h2'⟩ := mem_psiline.mp hq
    linear_combination -h2 + h2' - u * h0' + u' * h1
  · intro h
    refine ⟨![x, y, u * x + w], mem_philine.mpr ⟨rfl, by simp⟩, mem_psiline.mpr ⟨rfl, ?_⟩⟩
    simp only [dz_vec1, dz_vec2]
    exact h

/-- Z4: the meeting equation of the lines of a point `(X, Y, Z)` and a plane `(n, c)` is the
incidence `n·(X, Y, Z) = c`. -/
lemma meet_eq_iff {X Y Z n₀ n₁ n₂ c : 𝕜} (hX : X ≠ 0) (hn : n₂ ≠ 0) :
    -1 / X * (c / n₂) + Z / X = -(n₁ / n₂) * (Y / X) + -(n₀ / n₂) ↔
      n₀ * X + n₁ * Y + n₂ * Z = c := by
  have key : -1 / X * (c / n₂) + Z / X - (-(n₁ / n₂) * (Y / X) + -(n₀ / n₂)) =
      (n₀ * X + n₁ * Y + n₂ * Z - c) / (X * n₂) := by
    field_simp
    ring
  rw [← sub_eq_zero, key, div_eq_zero_iff, sub_eq_zero]
  simp [hX, hn]

/-! ### Z5: the quadric lemma -/

/-- A polynomial of degree `≤ 2` in `x₀, x₁, x₂` with coefficient vector `c`. -/
def quadForm (c : Fin 10 → 𝕜) (x : Fin 3 → 𝕜) : 𝕜 :=
  c 0 + c 1 * x 0 + c 2 * x 1 + c 3 * x 2 + c 4 * x 0 ^ 2 + c 5 * x 1 ^ 2 + c 6 * x 2 ^ 2 +
    c 7 * x 0 * x 1 + c 8 * x 0 * x 2 + c 9 * x 1 * x 2

/-- A polynomial of total degree `≤ 2` evaluates as a `quadForm`. -/
lemma exists_quadForm (q : MvPolynomial (Fin 3) 𝕜) (hq : q.totalDegree ≤ 2) :
    ∃ c : Fin 10 → 𝕜, ∀ x, MvPolynomial.eval x q = quadForm c x := by
  have key : ∀ d ∈ q.support, ∃ c : Fin 10 → 𝕜,
      (fun x : Fin 3 → 𝕜 => q.coeff d * ∏ i, x i ^ d i) = quadForm c := by
    intro d hd
    have hsum : d 0 + d 1 + d 2 ≤ 2 := by
      have hle := MvPolynomial.le_totalDegree hd
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hle
      exact le_trans hle hq
    have hcases : (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨
        (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) ∨
        (d 0 = 2 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 2 ∧ d 2 = 0) ∨
        (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 2) ∨ (d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 0) ∨
        (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 1) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 1) := by
      omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨![q.coeff d, 0, 0, 0, 0, 0, 0, 0, 0, 0], funext fun x => by
        simp [quadForm, Fin.prod_univ_three, h0, h1, h2]⟩
    · exact ⟨![0, q.coeff d, 0, 0, 0, 0, 0, 0, 0, 0], funext fun x => by
        simp [quadForm, Fin.prod_univ_three, h0, h1, h2]⟩
    · exact ⟨![0, 0, q.coeff d, 0, 0, 0, 0, 0, 0, 0], funext fun x => by
        simp [quadForm, Fin.prod_univ_three, h0, h1, h2]⟩
    · exact ⟨![0, 0, 0, q.coeff d, 0, 0, 0, 0, 0, 0], funext fun x => by
        simp [quadForm, Fin.prod_univ_three, h0, h1, h2]⟩
    · exact ⟨![0, 0, 0, 0, q.coeff d, 0, 0, 0, 0, 0], funext fun x => by
        simp [quadForm, Fin.prod_univ_three, h0, h1, h2]⟩
    · exact ⟨![0, 0, 0, 0, 0, q.coeff d, 0, 0, 0, 0], funext fun x => by
        simp [quadForm, Fin.prod_univ_three, h0, h1, h2]⟩
    · exact ⟨![0, 0, 0, 0, 0, 0, q.coeff d, 0, 0, 0], funext fun x => by
        simp [quadForm, Fin.prod_univ_three, h0, h1, h2]⟩
    · exact ⟨![0, 0, 0, 0, 0, 0, 0, q.coeff d, 0, 0], funext fun x => by
        simp [quadForm, Fin.prod_univ_three, h0, h1, h2]; ring⟩
    · exact ⟨![0, 0, 0, 0, 0, 0, 0, 0, q.coeff d, 0], funext fun x => by
        simp [quadForm, Fin.prod_univ_three, h0, h1, h2]; ring⟩
    · exact ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, q.coeff d], funext fun x => by
        simp [quadForm, Fin.prod_univ_three, h0, h1, h2]; ring⟩
  obtain ⟨c, hc⟩ := Finset.sum_induction (s := q.support)
    (fun d => fun x : Fin 3 → 𝕜 => q.coeff d * ∏ i, x i ^ d i)
    (fun F => ∃ c : Fin 10 → 𝕜, F = quadForm c)
    (fun F G ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, by
      rw [h₁, h₂]
      funext x
      simp only [Pi.add_apply, quadForm]
      ring⟩)
    ⟨0, by funext x; simp [quadForm]⟩ key
  refine ⟨c, fun x => ?_⟩
  rw [MvPolynomial.eval_eq', ← hc, Finset.sum_apply]

/-- Z5: let `q ≠ 0` have degree `≤ 2` and hold the lines `{(t, y i, u i t + w i)}`, `i ∈ S`, with
distinct `u i` and distinct `y i`. Outside a set `B` of at most two indices, each of these lines
meets every line `{(x, t, u' t + w')}` in `Z q`. -/
theorem quadric_good [CharZero 𝕜] {q : MvPolynomial (Fin 3) 𝕜} (hq0 : q ≠ 0)
    (hq : q.totalDegree ≤ 2) {ι : Type*} (S : Finset ι) (y u w : ι → 𝕜)
    (hu : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i ≠ u j) (hy : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → y i ≠ y j)
    (hS : ∀ i ∈ S, ∀ t, MvPolynomial.eval ![t, y i, u i * t + w i] q = 0) :
    ∃ B ⊆ S, B.card ≤ 2 ∧ ∀ i ∈ S, i ∉ B → ∀ x u' w' : 𝕜,
      (∀ t, MvPolynomial.eval ![x, t, u' * t + w'] q = 0) → u i * x + w i = u' * y i + w' := by
  obtain ⟨c, hc⟩ := exists_quadForm q hq
  -- the coefficients of `t²`, `t`, `1` on each line
  have hline : ∀ i ∈ S, c 6 * u i ^ 2 + c 8 * u i + c 4 = 0 ∧
      c 1 + c 3 * u i + 2 * c 6 * u i * w i + c 7 * y i + c 8 * w i + c 9 * y i * u i = 0 ∧
      c 0 + c 2 * y i + c 3 * w i + c 5 * y i ^ 2 + c 6 * w i ^ 2 + c 9 * y i * w i = 0 := by
    intro i hi
    have e : ∀ t : 𝕜, (c 6 * u i ^ 2 + c 8 * u i + c 4) * t ^ 2 +
        (c 1 + c 3 * u i + 2 * c 6 * u i * w i + c 7 * y i + c 8 * w i + c 9 * y i * u i) * t +
        (c 0 + c 2 * y i + c 3 * w i + c 5 * y i ^ 2 + c 6 * w i ^ 2 + c 9 * y i * w i) = 0 := by
      intro t
      have h := hS i hi t
      rw [hc] at h
      simp only [quadForm, dz_vec0, dz_vec1, dz_vec2] at h
      linear_combination h
    exact quad_eq_zero_of_three_roots (t₁ := 0) (t₂ := 1) (t₃ := 2) (by norm_num) (by norm_num)
      (by norm_num) (e 0) (e 1) (e 2)
  by_cases hS2 : S.card ≤ 2
  · exact ⟨S, Subset.refl _, hS2, fun i hi hiB => absurd hi hiB⟩
  push Not at hS2
  obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hS2
  -- three distinct `u` kill `c₄, c₆, c₈`
  obtain ⟨h6, h8, h4⟩ := quad_eq_zero_of_three_roots (hu _ hi₁ _ hi₂ h12) (hu _ hi₁ _ hi₃ h13)
    (hu _ hi₂ _ hi₃ h23) (hline i₁ hi₁).1 (hline i₂ hi₂).1 (hline i₃ hi₃).1
  refine ⟨S.filter fun i => c 3 + c 9 * y i = 0, filter_subset _ _, ?_, ?_⟩
  · -- at most two bad lines: three would kill every coefficient
    by_contra hB
    push Not at hB
    obtain ⟨j₁, hj₁, j₂, hj₂, j₃, hj₃, g12, g13, g23⟩ := Finset.two_lt_card.mp hB
    rw [mem_filter] at hj₁ hj₂ hj₃
    have hbad : ∀ j ∈ S, c 3 + c 9 * y j = 0 →
        (0 : 𝕜) * y j ^ 2 + c 9 * y j + c 3 = 0 ∧ (0 : 𝕜) * y j ^ 2 + c 7 * y j + c 1 = 0 ∧
          c 5 * y j ^ 2 + c 2 * y j + c 0 = 0 := by
      intro j hj hj0
      obtain ⟨-, hBj, hCj⟩ := hline j hj
      exact ⟨by linear_combination hj0,
        by linear_combination hBj - u j * hj0 - 2 * u j * w j * h6 - w j * h8,
        by linear_combination hCj - w j * hj0 - w j ^ 2 * h6⟩
    have hy12 := hy _ hj₁.1 _ hj₂.1 g12
    have hy13 := hy _ hj₁.1 _ hj₃.1 g13
    have hy23 := hy _ hj₂.1 _ hj₃.1 g23
    obtain ⟨a1, b1, d1⟩ := hbad _ hj₁.1 hj₁.2
    obtain ⟨a2, b2, d2⟩ := hbad _ hj₂.1 hj₂.2
    obtain ⟨a3, b3, d3⟩ := hbad _ hj₃.1 hj₃.2
    obtain ⟨-, h9, h3⟩ := quad_eq_zero_of_three_roots hy12 hy13 hy23 a1 a2 a3
    obtain ⟨-, h7, h1⟩ := quad_eq_zero_of_three_roots hy12 hy13 hy23 b1 b2 b3
    obtain ⟨h5, h2, h0⟩ := quad_eq_zero_of_three_roots hy12 hy13 hy23 d1 d2 d3
    apply hq0
    refine MvPolynomial.funext fun x => ?_
    rw [hc, map_zero]
    simp only [quadForm, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    ring
  · -- a good line meets every plane line in `Z q`
    intro i hi hiB x u' w' hpsi
    have hg : c 3 + c 9 * y i ≠ 0 := fun h => hiB (mem_filter.mpr ⟨hi, h⟩)
    have e1 := hS i hi x
    have e2 := hpsi (y i)
    rw [hc] at e1 e2
    simp only [quadForm, dz_vec0, dz_vec1, dz_vec2] at e1 e2
    have hm : (c 3 + c 9 * y i) * ((u i * x + w i) - (u' * y i + w')) = 0 := by
      linear_combination e1 - e2 - ((u i * x + w i) ^ 2 - (u' * y i + w') ^ 2) * h6 -
        x * ((u i * x + w i) - (u' * y i + w')) * h8
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hg)

/-! ### Z6: the bipartite configuration -/

/-- In `QuadSep`, `L.filter fun ℓ => (ℓ : Set _) ⊆ zeroSet q` elaborates over `Finset (Set _)`
(the image of `L` under the coercion). Its card is at most that of the filter over `L`. -/
lemma card_filter_coe_le (L : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜)))
    (q : MvPolynomial (Fin 3) 𝕜) :
    (L.filter fun ℓ => (ℓ : Set (Fin 3 → 𝕜)) ⊆ zeroSet q).card ≤
      (L.filter fun ℓ : AffineSubspace 𝕜 (Fin 3 → 𝕜) =>
        (ℓ : Set (Fin 3 → 𝕜)) ⊆ zeroSet q).card := by
  calc _ ≤ ((L.filter fun ℓ : AffineSubspace 𝕜 (Fin 3 → 𝕜) =>
        (ℓ : Set (Fin 3 → 𝕜)) ⊆ zeroSet q).image
          (SetLike.coe : AffineSubspace 𝕜 (Fin 3 → 𝕜) → Set (Fin 3 → 𝕜))).card := by
        refine card_le_card fun m hm => ?_
        rw [mem_filter] at hm
        obtain ⟨hm1, hm2⟩ := hm
        have hm1' : m ∈ L.sup fun a => ({(a : Set (Fin 3 → 𝕜))} : Finset (Set (Fin 3 → 𝕜))) :=
          hm1
        obtain ⟨a, ha, hma⟩ := mem_sup.mp hm1'
        rw [mem_singleton] at hma
        subst hma
        exact mem_image_of_mem _ (mem_filter.mpr ⟨ha, hm2⟩)
    _ ≤ _ := card_image_le

/-- Z6 and the application of `BipartiteBound`: with generic coordinates (Z3) the incidences of
`P` and `Q` inject into the meeting pairs of the `philine`s and `psiline`s, which satisfy
`QuadSep` with `s = k + 3`, `t = 2`. -/
theorem core_bound [CharZero 𝕜] (hB : BipartiteBound 𝕜) (P : Finset (Fin 3 → 𝕜))
    (Q : Finset (AffineSubspace 𝕜 (Fin 3 → 𝕜))) (k : ℕ)
    (X Y Z : (Fin 3 → 𝕜) → 𝕜) (n₀ n₁ n₂ c : AffineSubspace 𝕜 (Fin 3 → 𝕜) → 𝕜)
    (h1 : ∀ p ∈ P, X p ≠ 0) (h2 : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → X p ≠ X p')
    (h3 : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Y p * X p' ≠ Y p' * X p) (h4 : ∀ q ∈ Q, n₂ q ≠ 0)
    (h5 : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → c q * n₂ q' ≠ c q' * n₂ q)
    (hinc : ∀ p ∈ P, ∀ q ∈ Q, p ∈ q ↔ n₀ q * X p + n₁ q * Y p + n₂ q * Z p = c q)
    (hk2 : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → (P.filter fun p => p ∈ q ∧ p ∈ q').card ≤ k) :
    (((P ×ˢ Q).filter fun pq => pq.1 ∈ pq.2).card : ℝ) ≤
      100000 * (Real.sqrt P.card * Q.card + P.card * Real.sqrt Q.card) +
        (2 * P.card + ((k : ℝ) + 3) * Q.card) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin 3 → 𝕜) → AffineSubspace 𝕜 (Fin 3 → 𝕜),
      ∀ p, Φ p = philine (Y p / X p) (-1 / X p) (Z p / X p) := ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : AffineSubspace 𝕜 (Fin 3 → 𝕜) → AffineSubspace 𝕜 (Fin 3 → 𝕜),
      ∀ q, Ψ q = psiline (c q / n₂ q) (-(n₁ q / n₂ q)) (-(n₀ q / n₂ q)) := ⟨_, fun _ => rfl⟩
  have hy : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Y p / X p ≠ Y p' / X p' := by
    intro p hp p' hp' hne h
    rw [div_eq_div_iff (h1 p hp) (h1 p' hp')] at h
    exact h3 p hp p' hp' hne h
  have hu : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → -1 / X p ≠ -1 / X p' := by
    intro p hp p' hp' hne h
    rw [div_eq_div_iff (h1 p hp) (h1 p' hp')] at h
    exact h2 p hp p' hp' hne (by linear_combination h)
  have hx : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → c q / n₂ q ≠ c q' / n₂ q' := by
    intro q hq q' hq' hne h
    rw [div_eq_div_iff (h4 q hq) (h4 q' hq')] at h
    exact h5 q hq q' hq' hne h
  have hΦinj : Set.InjOn Φ P := by
    intro p hp p' hp' h
    by_contra hne
    apply hy p hp p' hp' hne
    have hm : (![0, Y p / X p, Z p / X p] : Fin 3 → 𝕜) ∈ Φ p' := by
      rw [← h, hΦ]
      exact mem_philine.mpr ⟨rfl, by simp⟩
    rw [hΦ] at hm
    have e := (mem_philine.mp hm).1
    rwa [dz_vec1] at e
  have hΨinj : Set.InjOn Ψ Q := by
    intro q hq q' hq' h
    by_contra hne
    apply hx q hq q' hq' hne
    have hm : (![c q / n₂ q, 0, -(n₀ q / n₂ q)] : Fin 3 → 𝕜) ∈ Ψ q' := by
      rw [← h, hΨ]
      exact mem_psiline.mpr ⟨rfl, by simp⟩
    rw [hΨ] at hm
    have e := (mem_psiline.mp hm).1
    rwa [dz_vec0] at e
  have hLc : (P.image Φ).card = P.card := card_image_of_injOn hΦinj
  have hMc : (Q.image Ψ).card = Q.card := card_image_of_injOn hΨinj
  have hLl : ∀ ℓ ∈ P.image Φ, IsLineK ℓ := by
    intro ℓ hℓ
    obtain ⟨p, -, rfl⟩ := mem_image.mp hℓ
    rw [hΦ]
    exact isLineK_philine _ _ _
  have hMl : ∀ m ∈ Q.image Ψ, IsLineK m := by
    intro m hm
    obtain ⟨q, -, rfl⟩ := mem_image.mp hm
    rw [hΨ]
    exact isLineK_psiline _ _ _
  have hLd : PwDisj (P.image Φ) := by
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp ha)
    obtain ⟨p', hp', rfl⟩ := mem_image.mp (mem_coe.mp hb)
    have hne : p ≠ p' := fun h => hab (congrArg Φ h)
    simp only [hΦ]
    exact disjoint_philine (hy p hp p' hp' hne)
  have hMd : PwDisj (Q.image Ψ) := by
    intro a ha b hb hab
    obtain ⟨q, hq, rfl⟩ := mem_image.mp (mem_coe.mp ha)
    obtain ⟨q', hq', rfl⟩ := mem_image.mp (mem_coe.mp hb)
    have hne : q ≠ q' := fun h => hab (congrArg Ψ h)
    simp only [hΨ]
    exact disjoint_psiline (hx q hq q' hq' hne)
  -- a point on a good line in `Z q` lies on every plane whose line is in `Z q`
  have hsep : QuadSep (P.image Φ) (Q.image Ψ) ((k : ℝ) + 3) 2 := by
    intro q hq0 hq
    by_contra hcon
    push Not at hcon
    obtain ⟨hL3, hM2⟩ := hcon
    have hM2c : 2 ≤ ((Q.image Ψ).filter fun m => (m : Set (Fin 3 → 𝕜)) ⊆ zeroSet q).card := by
      exact_mod_cast hM2
    have hM2' : 2 ≤ ((Q.image Ψ).filter fun m : AffineSubspace 𝕜 (Fin 3 → 𝕜) =>
        (m : Set (Fin 3 → 𝕜)) ⊆ zeroSet q).card := hM2c.trans (card_filter_coe_le _ q)
    have hM1 : 1 < ((Q.image Ψ).filter fun m : AffineSubspace 𝕜 (Fin 3 → 𝕜) =>
        (m : Set (Fin 3 → 𝕜)) ⊆ zeroSet q).card := by
      omega
    obtain ⟨m₁, hm₁, m₂, hm₂, hm12⟩ := Finset.one_lt_card.mp hM1
    rw [mem_filter] at hm₁ hm₂
    obtain ⟨q₁, hq₁, rfl⟩ := mem_image.mp hm₁.1
    obtain ⟨q₂, hq₂, rfl⟩ := mem_image.mp hm₂.1
    have hq12 : q₁ ≠ q₂ := fun h => hm12 (congrArg Ψ h)
    obtain ⟨S, hSdef⟩ : ∃ S : Finset (Fin 3 → 𝕜),
        S = P.filter fun p => (Φ p : Set (Fin 3 → 𝕜)) ⊆ zeroSet q := ⟨_, rfl⟩
    have hSmem : ∀ p, p ∈ S ↔ p ∈ P ∧ (Φ p : Set (Fin 3 → 𝕜)) ⊆ zeroSet q := fun p => by
      rw [hSdef, mem_filter]
    have hS3 : k + 3 ≤ S.card := by
      have hle : ((P.image Φ).filter fun ℓ => (ℓ : Set (Fin 3 → 𝕜)) ⊆ zeroSet q).card ≤
          S.card := by
        refine (card_filter_coe_le _ q).trans ?_
        rw [filter_image, hSdef]
        exact card_image_le
      have : ((k : ℝ) + 3) ≤ (S.card : ℝ) := hL3.trans (by exact_mod_cast hle)
      exact_mod_cast this
    obtain ⟨B, -, hB2, hgood⟩ := quadric_good hq0 hq S (fun p => Y p / X p) (fun p => -1 / X p)
      (fun p => Z p / X p)
      (fun i hi j hj hij => hu i ((hSmem i).mp hi).1 j ((hSmem j).mp hj).1 hij)
      (fun i hi j hj hij => hy i ((hSmem i).mp hi).1 j ((hSmem j).mp hj).1 hij)
      (fun i hi t => ((hSmem i).mp hi).2
        (show (![t, Y i / X i, -1 / X i * t + Z i / X i] : Fin 3 → 𝕜) ∈ Φ i by
          rw [hΦ]
          exact mem_philine.mpr ⟨rfl, rfl⟩))
    have hon : ∀ p ∈ S, p ∉ B → ∀ qj ∈ Q, (Ψ qj : Set (Fin 3 → 𝕜)) ⊆ zeroSet q → p ∈ qj := by
      intro p hpS hpB qj hqj hsub
      have hpP := ((hSmem p).mp hpS).1
      refine (hinc p hpP qj hqj).mpr ((meet_eq_iff (h1 p hpP) (h4 qj hqj)).mp ?_)
      refine hgood p hpS hpB (c qj / n₂ qj) (-(n₁ qj / n₂ qj)) (-(n₀ qj / n₂ qj)) fun t => ?_
      exact hsub (show (![c qj / n₂ qj, t, -(n₁ qj / n₂ qj) * t + -(n₀ qj / n₂ qj)] :
        Fin 3 → 𝕜) ∈ Ψ qj by
          rw [hΨ]
          exact mem_psiline.mpr ⟨rfl, rfl⟩)
    have hsub : S \ B ⊆ P.filter fun p => p ∈ q₁ ∧ p ∈ q₂ := by
      intro p hp
      obtain ⟨hpS, hpB⟩ := mem_sdiff.mp hp
      exact mem_filter.mpr ⟨((hSmem p).mp hpS).1, hon p hpS hpB q₁ hq₁ hm₁.2,
        hon p hpS hpB q₂ hq₂ hm₂.2⟩
    have hcard := card_le_card hsub
    have hk := hk2 q₁ hq₁ q₂ hq₂ hq12
    have hsd := le_card_sdiff B S
    omega
  have hI : ((P ×ˢ Q).filter fun pq => pq.1 ∈ pq.2).card ≤
      meetCount (P.image Φ) (Q.image Ψ) := by
    unfold meetCount meetPairs
    refine card_le_card_of_injOn (fun pq => (Φ pq.1, Ψ pq.2)) ?_ ?_
    · intro pq hpq
      rw [mem_coe, mem_filter, mem_product] at hpq
      obtain ⟨⟨hp, hq⟩, hin⟩ := hpq
      rw [mem_coe, mem_filter, mem_product]
      refine ⟨⟨mem_image_of_mem _ hp, mem_image_of_mem _ hq⟩, ?_, ?_⟩
      · show Φ pq.1 ≠ Ψ pq.2
        rw [hΦ, hΨ]
        exact philine_ne_psiline _ _ _ _ _ _
      · show ((Φ pq.1 : Set (Fin 3 → 𝕜)) ∩ Ψ pq.2).Nonempty
        rw [hΦ, hΨ]
        exact meet_iff.mpr ((meet_eq_iff (h1 _ hp) (h4 _ hq)).mpr ((hinc _ hp _ hq).mp hin))
    · intro a ha b hb hab
      rw [mem_coe, mem_filter, mem_product] at ha hb
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (hΦinj ha.1.1 hb.1.1 hab.1) (hΨinj ha.1.2 hb.1.2 hab.2)
  have hbd := hB (P.image Φ) (Q.image Ψ) ((k : ℝ) + 3) 2 (by positivity) (by norm_num) hLl hMl
    hLd hMd hsep
  rw [hLc, hMc] at hbd
  calc (((P ×ˢ Q).filter fun pq => pq.1 ∈ pq.2).card : ℝ)
      ≤ meetCount (P.image Φ) (Q.image Ψ) := by exact_mod_cast hI
    _ ≤ _ := hbd

/-! ### Z7: assembly -/

/-- **de Zeeuw's reduction**: the bipartite line bound gives Rudnev's point–plane bound over any
field of characteristic zero, with `C = 200006`. -/
theorem rudnevBound_of_bipartite [CharZero 𝕜] (hB : BipartiteBound 𝕜) : RudnevBound 𝕜 := by
  refine ⟨200006, by norm_num, ?_⟩
  intro P Q k hQ hPQ hk
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp only [empty_product, filter_empty, card_empty, Nat.cast_zero]
    positivity
  have hk1 : 1 ≤ k := by
    have hv : (![1, 0, 0] : Fin 3 → 𝕜) ≠ 0 := fun h => by simpa using congrFun h 0
    have hmem : p₀ ∈ P.filter (· ∈ lineAS p₀ ![1, 0, 0]) :=
      mem_filter.mpr ⟨hp₀, AffineSubspace.self_mem_mk' _ _⟩
    exact (card_pos.mpr ⟨p₀, hmem⟩).trans_le (hk _ (isLineK_lineAS p₀ hv))
  have hnorm : ∀ q ∈ Q, ∃ n : Fin 3 → 𝕜, n ≠ 0 ∧ ∃ c : 𝕜, ∀ x : Fin 3 → 𝕜,
      x ∈ q ↔ n 0 * x 0 + n 1 * x 1 + n 2 * x 2 = c := fun q hq => exists_normal (hQ q hq)
  choose! nv hnv cv hcv using hnorm
  have hdist : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ∃ x : Fin 3 → 𝕜,
      ¬ (nv q 0 * x 0 + nv q 1 * x 1 + nv q 2 * x 2 = cv q ↔
        nv q' 0 * x 0 + nv q' 1 * x 1 + nv q' 2 * x 2 = cv q') := by
    intro q hq q' hq' hne
    by_contra h
    push Not at h
    apply hne
    ext x
    rw [hcv q hq, hcv q' hq']
    exact h x
  obtain ⟨X, Y, Z, n₀, n₁, n₂, c, g1, g2, g3, g4, g5, ginc⟩ :=
    exists_generic P Q nv cv hnv hdist
  have hcore := core_bound hB P Q k X Y Z n₀ n₁ n₂ c g1 g2 g3 g4 g5
    (fun p _ q hq => (hcv q hq p).trans (ginc p q))
    (fun q hq q' hq' hne => card_two_planes_le hk1 hk (hQ q hq) (hQ q' hq') hne)
  have ha : (1 : ℝ) ≤ P.card := by exact_mod_cast card_pos.mpr ⟨p₀, hp₀⟩
  have hab : (P.card : ℝ) ≤ Q.card := by exact_mod_cast hPQ
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  rw [← Real.sqrt_eq_rpow]
  set a : ℝ := (P.card : ℝ)
  set b : ℝ := (Q.card : ℝ)
  have hb0 : 0 ≤ b := by linarith
  have hsa := Real.sqrt_nonneg a
  have hsb := Real.sqrt_nonneg b
  have hsab : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have key1 : a * Real.sqrt b ≤ Real.sqrt a * b := by
    have e : a * Real.sqrt b = Real.sqrt a * (Real.sqrt a * Real.sqrt b) := by
      rw [← mul_assoc, Real.mul_self_sqrt (by linarith)]
    rw [e]
    calc Real.sqrt a * (Real.sqrt a * Real.sqrt b)
        ≤ Real.sqrt a * (Real.sqrt b * Real.sqrt b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsab hsb) hsa
      _ = Real.sqrt a * b := by rw [Real.mul_self_sqrt hb0]
  have hkb : b ≤ k * b := le_mul_of_one_le_left hb0 hkR
  have hsab0 : 0 ≤ Real.sqrt a * b := mul_nonneg hsa hb0
  have hkb0 : 0 ≤ (k : ℝ) * b := mul_nonneg (by linarith) hb0
  linarith [hcore, key1, hkb, hsab0, hkb0, hab]

/-- Track D target: `RudnevBound ℂ` from `BipartiteBound ℂ`. -/
theorem rudnev_of_bipartite (hB : BipartiteBound ℂ) : RudnevBound ℂ :=
  rudnevBound_of_bipartite hB

/-- `RudnevBound ℂ` is `MP.HypRudnevC` verbatim. -/
lemma hypRudnevC_iff : MP.HypRudnevC ↔ RudnevBound ℂ := Iff.rfl

/-- `MP.HypRudnevC` from the bipartite line bound over `ℂ`. -/
theorem hypRudnevC_of_bipartite (hB : BipartiteBound ℂ) : MP.HypRudnevC :=
  hypRudnevC_iff.mpr (rudnev_of_bipartite hB)

end DeZeeuw

end Erdos655.CPS
