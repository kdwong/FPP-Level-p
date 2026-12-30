import SharedGK.Modules.Basic
import AlgebraicFPP.TransportHC

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g h : Type} [CommRing A] [HopfAlgebra ℂ A] 
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [rP : P.Presentation] {Q : GKCoordinates A h} [rQ : Q.Presentation]

  {j : h ≃ₗ⁅ℂ⁆ g}

namespace Identifies
open Langlands.HarishChandra ABPTV
variable (u : Identifies P Q (BialgEquiv.refl ℂ A) j)

/-- The rational action is unchanged when only the Lie algebra
coordinates change. -/
theorem pull_same (X : Representations.{0} P) :
    (u.pull rQ.separates X).coaction = X.coaction := by
  apply TauCeti.Comodule.ext
  change (u.pull rQ.separates X).coact = X.coact
  rw [u.coact]
  change (TensorProduct.map LinearMap.id (LinearMap.id : A →ₗ[ℂ] A)).comp X.coact = X.coact
  rw [TensorProduct.map_id, LinearMap.id_comp]

theorem pullHC_same (X : HC.{0} rP.pair) :
    (inCoordinates rQ (u.pullHC rQ.separates X)).coaction = (inCoordinates rP X).coaction :=
  u.pull_same X.obj

end Identifies
end ClassicalFPP.SectionTen
