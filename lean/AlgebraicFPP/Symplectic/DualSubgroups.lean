import AlgebraicFPP.Symplectic.DualAmbient

/-! The parabolic, its Levi, and the minimal parabolic for the reversed flag. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

open UnitaryCompactCoordinates
local notation "W" => (flagElement p q : UnitaryMatrixLie p q)
local notation "π" => reverseRows p q


open ABPTV RationalComodule
namespace BlockInductionCoordinates

theorem newParabolic_stable : StableLie Q.newAmbient (Q.conjugateAmbient.image Q.parabolic) :=
  Q.conjugateAmbient.stable_image _ (StableLie.of_inclusion Q.parabolicPair Q.parabolic_inclusion)

theorem newLevi_stable : StableLie Q.newAmbient (Q.conjugateAmbient.image Q.levi) :=
  Q.conjugateAmbient.stable_image _ (StableLie.of_inclusion Q.leviPair Q.levi_inclusion)

theorem newBorel_stable : StableLie Q.newSplitAmbient (Q.conjugateAmbient.image Q.borel) :=
  Q.splitAnti.stable_image _ (StableLie.of_inclusion Q.borelPair Q.oldBorelInclusion)

def newSplitLevi := compactPullback Q.newLevi_stable.pair Q.cartanRestriction

instance newSplitLevi_presentation : Q.newSplitLevi.Presentation :=
  closedPresentation Q.newLevi_stable.pair Q.splitLeviPairPresentation _ Q.cartanRestriction_surjective

theorem newSplitLevi_restriction :
    PairCompactRestriction Q.newLevi_stable.pair Q.newSplitLevi Q.cartanRestriction :=
  compactPullback_restrict _ _

theorem newBorel_inclusion :
    PairLieInclusion Q.newBorel_stable.pair Q.newSplitLevi
      (LieSubalgebra.inclusion (Q.conjugateAmbient.image_mono _ _ Q.borel_le)) :=
  inclusion_nested _ Q.newBorel_stable.inclusion
    (restrict_inclusion (compactPullback_restrict _ _) Q.newSplitLevi_restriction
      Q.newLevi_stable.inclusion)

def parabolicAnti : PairAntiEquiv Q.parabolicPair Q.newParabolic_stable.pair Q.realLevi :=
  Q.conjugateAmbient.subpair _ Q.parabolic_inclusion Q.newParabolic_stable.inclusion

def leviAnti : PairAntiEquiv Q.leviPair Q.newLevi_stable.pair Q.realLevi :=
  Q.conjugateAmbient.subpair _ Q.levi_inclusion Q.newLevi_stable.inclusion

def splitLeviAnti : PairAntiEquiv Q.splitLeviPair Q.newSplitLevi Q.realCartan :=
  Q.leviAnti.pull Q.split_restriction Q.newSplitLevi_restriction Q.realCartan_apply

def borelAnti : PairAntiEquiv Q.borelPair Q.newBorel_stable.pair Q.realCartan :=
  Q.splitAnti.subpair _ Q.oldBorelInclusion Q.newBorel_stable.inclusion

theorem projection_real (x : Q.parabolic) :
    Q.conjugateAmbient.hom _ _ Q.projection (Q.parabolicAnti.lie x) =
      Q.leviAnti.lie (Q.projection x) :=
  Q.conjugateAmbient.hom_apply _ _ _ _

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
