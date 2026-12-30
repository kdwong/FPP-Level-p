import SharedGK.Modules.Basic
import AlgebraicFPP.RealCenteredHighest
import ClassicalFPP.SectionNineEvenSeries

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}


variable (M : Matrices D (m+1) false)

theorem centered_root_algebra :
    positiveRootSubalgebra D.h D.positiveElement = positiveRootSubalgebra D.h M.centeredElement :=
  M.centered_positive_algebra.symm

theorem centered_highest_iff (δ : CompactType A₀) (μ : Module.Dual ℂ D.h) :
    D.IsHighestWeight δ μ ↔ M.centeredData.IsHighestWeight δ μ := by
  unfold CompactWeightData.IsHighestWeight
  rw [M.centered_root_algebra]
  rfl

theorem centered_constituent (κ : Fin (m+1) → ℕ) (δ : CompactType A₀) :
    M.Constituent κ δ ↔ M.centered.Constituent κ δ :=
  or_congr (M.centered_highest_iff _ _) (and_congr_right fun _ ↦ M.centered_highest_iff _ _)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
