import AlgebraicFPP.InductionStageCohomology
import AlgebraicFPP.InductionStageTwist
import ClassicalFPP.NormalizedInductionUnique

/-! Uniqueness of cohomological induction in fixed coordinates. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
namespace InductionStage
variable (I : InductionStage P B)

/-- Joint uniqueness of ordinary coinduction and its derived
Zuckerman module, with an arbitrary isomorphic inducing coefficient. -/
theorem induced_iso {U V : Representations.{0} I.parabolicPair}
    {M : Representations.{0} I.ambientPair} {Y : Representations.{0} P} {n : ℕ}
    (hm : IsCoinduced I.parabolic.incl U M)
    (hy : IsDerivedZuckerman I.compact.coordinate.toCoalgHom.toLinearMap n M Y)
    (e : U ≅ V) : Nonempty (Y ≅ I.induced n V) := by
  obtain ⟨a⟩ := hm.nonempty_iso (I.isCoinduced V) e
  obtain ⟨b⟩ := isDerivedZuckerman_nonempty_iso R.preservesBracket
    I.ambientPresentation.preservesBracket I.compact.coordinate.toCoalgHom.toLinearMap hy
  exact ⟨b ≪≫ (I.derived n).mapIso a⟩

end InductionStage

end ClassicalFPP
