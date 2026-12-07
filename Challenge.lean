/-
Copyright 2026 The Formal Conjectures Authors.
Modifications copyright 2026 CRX.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 655, general-position variant

Let `X` be `n` points in the plane such that no circle centred at a point of `X` contains three other
points of `X`, no three points of `X` are collinear and no four lie on a circle. Then `X` determines
at least `(1 + c) n / 2` distinct distances, for a constant `c > 0` and every large `n`
(https://www.erdosproblems.com/655).

The definitions and the statement are copied from google-deepmind/formal-conjectures:
`FormalConjectures/ErdosProblems/655.lean` (`erdos_655.variants.general_position`),
`FormalConjecturesForMathlib/Geometry/2d.lean`, `FormalConjecturesForMathlib/Geometry/Metric.lean`
and `FormalConjecturesForMathlib/Data/Set/Triplewise.lean`. The attribute line is omitted.
-/

@[expose] public section

open scoped Finset

namespace Set

/-- The ternary relation `r` holds triplewise on the set `s`
if `r x y z` for all *distinct* `x y z ∈ s`. -/
protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

/-- We say a subset `A` of points in the plane is non-trilinear
if it contains no three points that lie on the same line. -/
def NonTrilinear {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ ({x, y, z} : Set P))

/-- `NoFourConcyclic X` means that no four distinct points of `X` lie on a common circle. -/
def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬Cospherical T

/-- A collection $x_1, \dots, x_n\in\mathbb{R}^2$ is in _general position_
if no three are collinear and no four lie on a circle. -/
def InGeneralPosition (X : Set ℝ²) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

end EuclideanGeometry

/-- The set of distances determined by a finite set of points in a metric space. -/
noncomputable def distanceSet {X : Type*} [MetricSpace X] (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

/-- Given a finite set of points in a metric space, we define the number of distinct distances
between pairs of points. -/
noncomputable def distinctDistances {X : Type*} [MetricSpace X] (points : Finset X) : ℕ :=
  #(distanceSet points)

open Filter Finset EuclideanGeometry

namespace Erdos655

/-- A collection $x_1, \dots, x_n\in\mathbb{R}^2$ is _valid_ if
no circle whose centre is one of the $x_i$ contains three other points. -/
def IsValid (X : Finset ℝ²) : Prop :=
  ∀ᵉ (x ∈ X) (r > 0), ¬3 ≤ (Metric.sphere x r ∩ X).ncard

/-- Erdős Problem 655 for points in general position
(`Erdos655.erdos_655.variants.general_position` in Formal Conjectures). -/
theorem erdos_655.variants.general_position :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ (X : Finset ℝ²), #X = n → IsValid X →
      InGeneralPosition X → (1 + c) * n / 2 ≤ distinctDistances X := by
  sorry

end Erdos655
