import AlgebraicFPP.Symplectic.AffineCompactMotion
import AlgebraicFPP.Symplectic.RealAffineInduction
import ClassicalFPP.SectionFiveQuaternionicNormalizedEvaluation
import ClassicalFPP.SectionFiveQuaternionicDeformationCompactPicture
import ClassicalFPP.SectionFiveQuaternionicNormalizedMovingTrace
import ClassicalFPP.SectionFiveQuaternionicDeformationLeviCharacter
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientInduction
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.OrdinaryCompactFixedFibre

/-! The actual normalized quaternionic induced action on the full ambient Lie algebra. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 660000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable {s m : ℕ} {lam : Fin s → ℕ}
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
local notation "χ" => quaternionicResidualOrdinaryStandardParameters s m lam
local notation "ψ" => quaternionicResidualOrdinaryLeviParameters s m lam
local notation "S" x => (((N).parameterFunctor (χ x) (P).preservesBracket).obj (Z lam))

private local instance : AddCommMonoid (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommMonoid
private local instance : AddCommGroup (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommGroup
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ g :=
  isKilling_complexification (L := quaternionicSymplecticRealLie ε)
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
private local instance sourceCoordinateCommRing : CommRing A := inferInstance
private local instance sourceCoordinateAlgebra : Algebra ℂ A := inferInstance
private local instance sourceCoordinateModule : Module ℂ A := Algebra.toModule
private local instance sourceCoordinateHopf : HopfAlgebra ℂ A := inferInstance

namespace QuaternionicDeformationParameters

variable (D : QuaternionicDeformationParameters s m lam)


attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

private theorem normalized_span : (N).parabolicData.parabolic.toSubmodule ⊔
      (P).pairCoordinates.inclusion.range.toSubmodule = ⊤ :=
  (congrArg (fun Q : LieSubalgebra ℂ g ↦
    (N).parabolicData.parabolic.toSubmodule ⊔ Q.toSubmodule = ⊤)
    (P).range_eq_fixed).mpr (quaternionicNormalizedParabolic_compact_sum (s := s) m)

private theorem normalized_variation (v : ℝ) (Y : (N).parabolicData.parabolic) :
    (χ (D.exponentsAt v)).differential Y - (χ (D.exponentsAt 0)).differential Y =
      (v : ℂ) * quaternionicMovingBlockTrace m D.moving Y.val := by
  have hzero : D.exponentsAt 0 = D.exponents := by
    ext i
    simp [exponentsAt]
  exact (congrArg (fun t : Fin s → ℝ ↦
    (χ (D.exponentsAt v)).differential Y - (χ t).differential Y) hzero).trans
    (D.normalizedStandardParametersAt_differential v Y)

/-- Evaluation-preserving compact equivalences and affine Lie actions
on the original quaternionic ordinary series. -/
abbrev exists_normalizedStandardAffineCompactFamily :=
  (P).affineParameterFamily (quaternionicResidualOrdinaryLeviPair s m d) (N)
    (quaternionicResidualCompactMotion s m d) (fun v ↦ χ (D.exponentsAt v))
    (fun v ↦ quaternionicResidualOrdinaryStandardParameters_trivial s m lam (D.exponentsAt v))
    (quaternionicMovingBlockTrace m D.moving) (normalized_span (s := s) (m := m))
    (quaternionicMovingBlockTrace_compact_zero m D.moving)
    (normalized_variation D) (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
    (Z lam)

end QuaternionicDeformationParameters
end ClassicalFPP.SectionFive
