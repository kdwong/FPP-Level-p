import SharedGK.Modules.Basic
import AlgebraicFPP.TransportLeviCharacter
import AlgebraicFPP.TransportHC
import AlgebraicFPP.HCRealization
import AlgebraicFPP.Symplectic.CoordinateDegree
import AlgebraicFPP.Symplectic.CoordinateInduction

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I J g h : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing I] [HopfAlgebra ℂ I] [CommRing J] [HopfAlgebra ℂ J]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g} [rP : P.pairCoordinates.Presentation]
  {S : CartanPair B h} [rS : S.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P I} [rR : R.ambientPair.Presentation]
  {U : ProperThetaStableParabolic S J} [rU : U.ambientPair.Presentation]


namespace ParabolicCoordinates

variable (t : CartanTransport U.C.h R.C.h)
  (hp : t.Positive U.C.positiveElement R.C.positiveElement) (hg : t.e U.grading = R.grading)

variable (d : ParabolicCoordinates R U) (hd : d.lie = t.F)

open ABPTV Langlands.HarishChandra

include hp hg hd in
/-- A proper weakly good realization is carried to a proper weakly good
realization. The degree is the dimension of the compact radical. -/
theorem inducingHC
    (X : HC.{0} rP.pair) (Y : HC.{0} rS.pair)
    (e : d.full.pull rS.separates X.obj ≅ Y.obj)
    (Z : HC.{0} R.leviPresentation.pair) (ξ : Module.Dual ℂ R.C.h)
    (hs : Simple Z) (hχ : R.HasLeviInfinitesimalCharacter Z.obj ξ)
    (hw : ∀ β, 0 ≤ R.shiftedPairing ξ β)
    (hi : Nonempty (X.obj ≅ R.rightCohomologicalInduction R.degree Z.obj)) :
    HasProperWeaklyGoodRangeRealization rS Y := by
  refine ⟨J, inferInstance, inferInstance, U, rU,
    d.on_levi.pullHC rU.separates Z, t.dualEquiv.symm ξ,
    d.on_levi.simple_pullHC rU.separates Z hs,
    levi_character t hp hg d hd rU.separates Z.obj ξ hχ,
    transport_shiftedPairing t hg ξ hw,?_⟩
  obtain ⟨a⟩ := hi
  obtain ⟨b⟩ := d.right_induction rS.separates rR.separates rU.separates Z.obj R.degree
  rw [d.degree]
  exact ⟨e.symm ≪≫ d.full.pullIso rS.separates a ≪≫ b⟩

end ParabolicCoordinates
end ClassicalFPP
