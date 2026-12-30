import SharedGK.Modules.Basic
import AlgebraicFPP.Main
import AlgebraicFPP.TransportIndefiniteness
import AlgebraicFPP.TransportFirstLevel
import AlgebraicFPP.TransportHCParameter

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

open ABPTV Langlands.HarishChandra LieModule RationalComodule SectionTen TauCeti.Comodule
open scoped Classical

namespace CompactWeightData
variable {A g h : Type} [CommRing A] [HopfAlgebra ℝ A] 
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} {Q : CartanPair A h} (D : CompactWeightData Q)
  {H : LieSubalgebra ℂ P.k} [H.IsCartanSubalgebra] (t : CartanTransport D.h H)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "W₀" => D.transported t hs

variable [rP : P.pairCoordinates.Presentation] [rQ : Q.pairCoordinates.Presentation]

/-- The vectors which witness indefiniteness in the transformed
representation also witness it in the original representation. -/
theorem presented_transported
    (C : PositiveCartan (ℂ ⊗[ℝ] g)) (J : PositiveCartan (ℂ ⊗[ℝ] h))
    (a : CartanTransport C.h J.h) (hp : a.Positive C.positiveElement J.positiveElement)
    (i : Identifies P.pairCoordinates Q.pairCoordinates
      (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)) a.F.symm)
    (hi : t.F = i.compactLie)
    (hr : ∀ y : h, ∃ x : g, a.F.symm (1 ⊗ₜ[ℝ] y) = 1 ⊗ₜ[ℝ] x)
    (hw : ∀ X : HC.{0} rP.pair,
      HasProperWeaklyGoodRangeRealization rQ (i.pullHC rQ.separates X) →
      HasProperWeaklyGoodRangeRealization rP X)
    (h : PresentedFirstLevelAssertion D J) :
    PresentedFirstLevelAssertion (W₀) C := by
  intro X b Λ hX hb hχ hno hout
  let Y := i.pullHC rQ.separates X
  let ξ := PositiveCartan.ParameterTransport.parameter a hp Λ
  have hξ : HasInfinitesimalCharacter Y.obj.lieAction ξ.centralCharacter :=
    character_pullHC a hp i X Λ hχ
  apply i.indefinite_of_pullHC (D := D) (W := W₀) X hr b (D.firstLevel_transported t hs i hi X)
  exact h Y (i.pullHC_form X hr b) ξ
    (irreducible_pullHC a i X hX) (i.pullHC_nondegenerate X hr b hb) hξ (mt (hw X) hno)
    (PositiveCartan.ParameterTransport.outside a hp Λ hout)

end CompactWeightData
end ClassicalFPP
