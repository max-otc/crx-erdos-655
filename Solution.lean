module

public import Erdos655.Final

/-! # Erdős Problem 655, general-position variant: the proof of the theorem of `Challenge.lean` -/

public section

open scoped Finset EuclideanGeometry
open Filter Finset EuclideanGeometry

namespace Erdos655

theorem erdos_655.variants.general_position :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ (X : Finset ℝ²), #X = n → IsValid X →
      InGeneralPosition X → (1 + c) * n / 2 ≤ distinctDistances X :=
  erdos_655_general_position

end Erdos655

end
