import ClassicalFPP.SectionFiveQuaternionicDiagonalGrading
import ClassicalFPP.RootGradedLeviDecomposition

/-! The zero-grade Levi and positive radical of a quaternionic diagonal grading. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "h" => minusculeCartan (I := I)

variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε

/-- The zero real-grade Levi algebra in the original quaternionic real form. -/
def quaternionicGradedLevi (a : I → ℝ) : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) :=
  (zeroRealRootSubalgebra h (symplecticDiagonalParameter a)).comap (E).toLieHom

/-- The positive real-grade radical in the original quaternionic real form. -/
def quaternionicGradedRadical (a : I → ℝ) : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) :=
  (positiveRootSubalgebra h (symplecticDiagonalParameter a)).comap (E).toLieHom

/-- The original nonnegative parabolic is the vector-space sum of its
zero-grade Levi algebra and positive-grade radical. -/
theorem quaternionicGradedParabolic_levi_sup_radical (a : I → ℝ) :
    (quaternionicGradedParabolic ε hε a).toSubmodule =
      (quaternionicGradedLevi ε hε a).toSubmodule ⊔
        (quaternionicGradedRadical ε hε a).toSubmodule := by
  let f := (E).toLinearEquiv.toLinearMap
  have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (E).surjective
  have hle₁ : (zeroRealRootSubalgebra h (symplecticDiagonalParameter a)).toSubmodule ≤
      LinearMap.range f := by rw [hr]; exact le_top
  have hle₂ : (positiveRootSubalgebra h (symplecticDiagonalParameter a)).toSubmodule ≤
      LinearMap.range f := by rw [hr]; exact le_top
  have hc := Submodule.comap_sup_of_injective (f := f) (E).injective hle₁ hle₂
  change ((nonnegativeRootSubalgebra h (symplecticDiagonalParameter a)).toSubmodule).comap f =
    ((zeroRealRootSubalgebra h (symplecticDiagonalParameter a)).toSubmodule).comap f ⊔
      ((positiveRootSubalgebra h (symplecticDiagonalParameter a)).toSubmodule).comap f
  rw [nonnegative_eq_zero_sup_positive h (symplecticDiagonalParameter a)]
  exact hc

theorem quaternionicGradedLevi_le_parabolic (a : I → ℝ) :
    quaternionicGradedLevi ε hε a ≤ quaternionicGradedParabolic ε hε a := by
  change (quaternionicGradedLevi ε hε a).toSubmodule ≤
    (quaternionicGradedParabolic ε hε a).toSubmodule
  rw [quaternionicGradedParabolic_levi_sup_radical]
  exact le_sup_left

theorem quaternionicGradedLevi_disjoint_radical (a : I → ℝ) :
    Disjoint (quaternionicGradedLevi ε hε a).toSubmodule
      (quaternionicGradedRadical ε hε a).toSubmodule := by
  change Disjoint
    (((zeroRealRootSubalgebra h (symplecticDiagonalParameter a)).toSubmodule).comap
      (E).toLinearEquiv.toLinearMap)
    (((positiveRootSubalgebra h (symplecticDiagonalParameter a)).toSubmodule).comap
      (E).toLinearEquiv.toLinearMap)
  rw [disjoint_iff, ← Submodule.comap_inf]
  have hd := disjoint_zero_positive_rootSubalgebra h (symplecticDiagonalParameter a)
  rw [disjoint_iff] at hd
  rw [hd]
  change LinearMap.ker (E).toLinearEquiv.toLinearMap = ⊥
  exact LinearMap.ker_eq_bot.mpr (E).injective

theorem quaternionicGradedParabolic_lie_radical (a : I → ℝ)
    {x y : ℂ ⊗[ℝ] g₀}
    (hx : x ∈ quaternionicGradedParabolic ε hε a)
    (hy : y ∈ quaternionicGradedRadical ε hε a) :
    ⁅x, y⁆ ∈ quaternionicGradedRadical ε hε a := by
  change (E) ⁅x, y⁆ ∈ positiveRootSubalgebra h (symplecticDiagonalParameter a)
  rw [LieEquiv.map_lie]
  exact nonnegative_lie_positive h (symplecticDiagonalParameter a) hx hy

end ClassicalFPP.SectionFive
