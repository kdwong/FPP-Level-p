import AlgebraicFPP.QuaternionicHighest
import AlgebraicFPP.GeneralLowest
import AlgebraicFPP.Main

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

open CategoryTheory Langlands.HarishChandra ABPTV
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]

/-- Every simple Harish-Chandra module for the quaternionic special
linear group has a lowest compact type labelled by a partition. -/
theorem exists_lowest_partition (hD : D.HasKillingNorm)
    [R : P.pairCoordinates.Presentation] (X : HC.{0} R.pair) (hX : Simple X) :
    ∃ (τ : CompactType A₀) (μ : Fin n → ℕ), Antitone μ ∧
      D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction τ ∧
      D.IsHighestWeight τ (weight C.q (row μ)) := by
  letI : Nontrivial (inCoordinates (P := P.pairCoordinates) R X).V := ((inCoordinates_simple (P := P.pairCoordinates) R X).mp hX).1
  obtain ⟨τ,hτ⟩ := D.exists_lowest (inCoordinates (P := P.pairCoordinates) R X).coaction
  obtain ⟨ν,hν,_⟩ := hτ.2
  obtain ⟨μ,hm,rfl⟩ := C.highest_weight hD hν
  exact ⟨τ,μ,hm,hτ,hν⟩

end Matrices
end TypeC
end ClassicalFPP.SectionNine
