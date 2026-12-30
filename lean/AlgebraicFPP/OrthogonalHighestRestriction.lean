import SharedGK.Modules.Basic
import AlgebraicFPP.CompactHighestOccurrence
import AlgebraicFPP.OrthogonalCompactDifferential
import AlgebraicFPP.OrthogonalExhaustion
import AlgebraicFPP.RealAngularParabolic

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

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (C : ReflectionPair (ambient P ha) R.pair)
local notation "E₀" => ambientPresentation P ha
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

local notation "f₀" => ReflectionPair.coordinateMap (E₀) R C

/-- Occurrence in the restriction of an orthogonal representation
is detected by one vector satisfying the highest-weight equations. -/
theorem occurrence_in_orthogonal_restriction (L : BottomLayerCartan D Q)
    (τ : CompactType A) (δ : CompactType A₀) (ξ : Module.Dual ℂ D.h)
    (hδ : D.IsHighestWeight δ ξ)
    (hτ : D.HasHighestVector (corestrictRationalComodule (f₀).toCoalgHom τ.action) ξ) :
    ∃ v : ((E₀).action δ.action).IntertwiningMap ((R.action τ.action).comp C.i),
      v.toLinearMap ≠ 0 := by
  let c := corestrictRationalComodule (f₀).toCoalgHom τ.action
  obtain ⟨b,hb⟩ := L.occurs_of_highest_vector ha c δ ξ hδ hτ
  have he : (E₀).action c = (R.action τ.action).comp C.i :=
    ReflectionPair.restricted_action (E₀) R C τ.action
  rw [← he]
  letI := δ.action
  letI := c
  exact ⟨(E₀).homEquiv δ.action c b,hb⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
