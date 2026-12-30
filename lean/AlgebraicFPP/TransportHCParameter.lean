import SharedGK.Modules.Basic
import AlgebraicFPP.Main
import AlgebraicFPP.TransportHC
import AlgebraicFPP.TransportCentralCharacter

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 330000

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

open ABPTV Langlands.HarishChandra LieModule RationalComodule SectionTen TauCeti.Comodule
open scoped Classical

namespace CompactWeightData
variable {A g h : Type} [CommRing A] [HopfAlgebra ℝ A] 
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} {Q : CartanPair A h} (D : CompactWeightData Q)
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
variable [rP : P.pairCoordinates.Presentation] [rQ : Q.pairCoordinates.Presentation]

variable {C : PositiveCartan (ℂ ⊗[ℝ] g)} {J : PositiveCartan (ℂ ⊗[ℝ] h)}
  (a : CartanTransport C.h J.h) (hp : a.Positive C.positiveElement J.positiveElement)
  (i : Identifies P.pairCoordinates Q.pairCoordinates
    (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)) a.F.symm)

theorem character_pullHC (X : HC.{0} rP.pair) (Λ : C.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    HasInfinitesimalCharacter (i.pullHC rQ.separates X).obj.lieAction
      (PositiveCartan.ParameterTransport.parameter a hp Λ).centralCharacter := by
  rw [i.pullHC_action]
  exact PositiveCartan.ParameterTransport.hasInfinitesimalCharacter a hp Λ hχ

theorem irreducible_pullHC (X : HC.{0} rP.pair)
    (hx : (inCoordinates (P := P.pairCoordinates) rP X).IsIrreducible) :
    (inCoordinates (P := Q.pairCoordinates) rQ (i.pullHC rQ.separates X)).IsIrreducible :=
  (inCoordinates_simple rQ _).mp (i.simple_pullHC rQ.separates X
    ((inCoordinates_simple rP X).mpr hx))

end CompactWeightData
end ClassicalFPP
