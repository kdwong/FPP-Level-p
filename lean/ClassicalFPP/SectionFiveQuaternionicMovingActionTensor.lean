import ClassicalFPP.SectionFiveQuaternionicMovingReference

/-! The actual evaluated noncompact action along the quaternionic deformation. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (p q : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (p q : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
variable (n m : ℕ)
local notation "s" => n + 1
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "Coord" => quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
local notation "Z" μ => quaternionicResidualOrdinarySymmetricCoefficient s m μ
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  isKilling_complexification
    (L := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s)))
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m (quaternionicResidualRegularParameters s)
private local instance sourceCoordinateCommRing : CommRing A := inferInstance
private local instance sourceCoordinateAlgebra : Algebra ℂ A := inferInstance
private local instance sourceCoordinateModule : Module ℂ A := Algebra.toModule
private local instance sourceCoordinateHopf : HopfAlgebra ℂ A := inferInstance
variable (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)))
local notation "U" => (Fin δ.dim → ℂ)
private local instance sourceTypeComodule : TauCeti.Comodule ℂ A U := δ.action
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m (quaternionicResidualRegularParameters s)
local notation "χ" => quaternionicResidualOrdinaryStandardParameters s m
local notation "S" μ:max x:max => (((N).parameterFunctor (χ μ x) (P).preservesBracket).obj (Z μ))
local notation "g₀" => quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))
local notation "g" => ℂ ⊗[ℝ] g₀

section CompactMovingActionIdentities

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

/-- The actual moving infinitesimal action on the original tensor
`U tensor p`, on the common compact realization of the standard module. -/
def quaternionicResidualOrdinaryMovingActionTensor
    (μ : Weight s) (F : QuaternionicDeformationParameters s m μ)
    (π : ℝ → g →ₗ⁅ℂ⁆ Module.End ℂ (S μ (F.exponentsAt 0)).V)
    (j : U →ₗ[ℂ] (S μ (F.exponentsAt 0)).V) :
    (U ⊗[ℂ] (P).p) →ₗ[ℂ] (S μ (F.exponentsAt 0)).V :=
  (TensorProduct.lift ((π 1).toLinearMap - (π 0).toLinearMap)).comp
    ((TensorProduct.map (P).p.subtype j).comp (TensorProduct.comm ℂ U (P).p).toLinearMap)

/-- Evaluation carries the moving infinitesimal action to the scalar
contraction given by the moving block trace. -/
theorem movingActionTensor_evaluation
    (μ : Weight s) (F : QuaternionicDeformationParameters s m μ)
    (π : ℝ → g →ₗ⁅ℂ⁆ Module.End ℂ (S μ (F.exponentsAt 0)).V)
    (hEval : ∀ (X : g) u,
      (N).parameterEvaluation (P).preservesBracket (χ μ (F.exponentsAt 0)) (Z μ)
          (π 1 X u - π 0 X u) =
        quaternionicMovingBlockTrace m F.moving X •
          (N).parameterEvaluation (P).preservesBracket (χ μ (F.exponentsAt 0)) (Z μ) u)
    (j : U →ₗ[ℂ] (S μ (F.exponentsAt 0)).V) :
    ((N).parameterEvaluation (P).preservesBracket (χ μ (F.exponentsAt 0)) (Z μ)).comp
        (quaternionicResidualOrdinaryMovingActionTensor n m δ μ F π j) =
      quaternionicOriginalMovingEvaluation s m F.moving
        (((N).parameterEvaluation (P).preservesBracket (χ μ (F.exponentsAt 0)) (Z μ)).comp j) := by
  apply TensorProduct.ext'
  intro u X
  exact hEval X.val (j u)

end CompactMovingActionIdentities

end ClassicalFPP.SectionFive
