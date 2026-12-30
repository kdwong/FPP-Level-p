import ClassicalFPP.ComplexMomentsHorizontal

/-! The two radial difference relations. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexMoments
open SphericalMoments

variable {B : Type*} [CommRing B] [Algebra ℂ B] {ι : Type*} [Fintype ι]
variable {z w : B} {T : Derivation ℂ B B} {E F : ι → Derivation ℂ B B} {a : ℝ}

theorem Coordinates.right (h : Coordinates z w T E F a) (m n : ℕ) :
    (∑ i, E i (F i (kernel z w m n))) - (n:ℂ) • T (kernel z w m n) =
      ((n:ℂ)*(n+a)) • kernel z w m n -
        ((n:ℂ)*(m+n+a)) • kernel z w m (n-1) := by
  rw [h.horizontal,circle_kernel z w T h.first h.second]
  module

theorem Coordinates.left (h : Coordinates z w T E F a) (m n : ℕ) :
    (∑ i, E i (F i (kernel z w m n))) + ((m:ℂ)+a) • T (kernel z w m n) =
      ((m:ℂ)*(m+a)) • kernel z w m n -
        ((m:ℂ)*(m+n+a)) • kernel z w (m-1) n := by
  rw [h.horizontal,circle_kernel z w T h.first h.second]
  module

end ClassicalFPP.ComplexMoments
