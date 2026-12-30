import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberWallKernel
import AlgebraicFPP.Symplectic.ChamberGallery
import AlgebraicFPP.Symplectic.ChamberDetectingFactors
import AlgebraicFPP.Symplectic.ChamberEndInvariant
import AlgebraicFPP.Symplectic.ChamberEndUnique
import AlgebraicFPP.Symplectic.ChamberPositiveDegree
import AlgebraicFPP.Symplectic.ChamberPairAction
import AlgebraicFPP.Symplectic.ChamberDefiningQuotient
import AlgebraicFPP.Symplectic.ChamberPairedLine
import AlgebraicFPP.Symplectic.ChamberEndCriterion
import AlgebraicFPP.Symplectic.ChamberSignedBound
import AlgebraicFPP.Symplectic.ChamberJointDegree
import AlgebraicFPP.Symplectic.ChamberContraction
import AlgebraicFPP.Symplectic.ChamberLowestKernel
import AlgebraicFPP.Symplectic.ChamberEndTangent
import AlgebraicFPP.Symplectic.ChamberResidualProjection
import ClassicalFPP.HermitianLieConstituentDetection
import ClassicalFPP.SectionThreeLocalFactors
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation

/-! Detection of a compact irreducible summand in a complementary weight space. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj BigOperators Quaternion DirectSum

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open Chamber

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2200000 in
theorem endTensor_irreducible_of_complementary_weight (n m : ℕ)
    (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra (n + 1 + m)))
    (detectingNegative : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (a : QuaternionicOrdinaryChamber (n + 1))
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (F : ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) →ₗ[ℂ] U) :
  let s := n + 1
  let endTensorLocalLie := Chamber.endTensorLocalLie (n := n) m
  let endTensorLocalAdjoint := Chamber.endTensorLocalAdjoint (n := n) m
  let actionP := quaternionicCompactMatrixLieHom (s + m) detectingPositive.action
  let actionN := quaternionicCompactMatrixLieHom s detectingNegative.action
  let actionPair := Chamber.pairAction actionP actionN
  letI : LieRingModule
      (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ)
      ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
    LieRingModule.compLieHom _ actionPair
  letI : LieModule ℂ
      (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ)
      ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
    LieModule.compLieHom _ actionPair
  letI endLocalTensorRing (a : QuaternionicOrdinaryChamber s) :
      LieRingModule (endTensorLocalLie a)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
    LieRingModule.compLieHom _ (endTensorLocalLie a).incl
  letI endLocalTensorModule (a : QuaternionicOrdinaryChamber s) :
      LieModule ℂ (endTensorLocalLie a)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
    LieModule.compLieHom _ (endTensorLocalLie a).incl
  ∀ (K : LieSubmodule ℂ (endTensorLocalLie a)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))),
    F.comp K.incl.toLinearMap ≠ 0 →
    ∃ T : LieSubmodule ℂ (endTensorLocalLie a)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
      T ≤ K ∧ LieModule.IsIrreducible ℂ (endTensorLocalLie a) T ∧
        F.comp T.incl.toLinearMap ≠ 0 := by
    intro s endTensorLocalLie endTensorLocalAdjoint actionP actionN actionPair K hFK
    letI : LieRingModule
        (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
      LieRingModule.compLieHom _ actionPair
    letI : LieModule ℂ
        (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
      LieModule.compLieHom _ actionPair
    letI endLocalTensorRing (a : QuaternionicOrdinaryChamber s) :
        LieRingModule (endTensorLocalLie a)
          ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
      LieRingModule.compLieHom _ (endTensorLocalLie a).incl
    letI endLocalTensorModule (a : QuaternionicOrdinaryChamber s) :
        LieModule ℂ (endTensorLocalLie a)
          ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
      LieModule.compLieHom _ (endTensorLocalLie a).incl
    refine (quaternionicCompact_exists_positive_adjoint_form (s + m) detectingPositive.action).elim
      fun h hh ↦ ?_
    refine (quaternionicCompact_exists_positive_adjoint_form s detectingNegative.action).elim
      fun k hk ↦ ?_
    letI : InnerProductSpace.Core ℂ (Fin detectingPositive.dim → ℂ) :=
      positiveHermitianCore h hh.1 hh.2.2
    letI : NormedAddCommGroup (Fin detectingPositive.dim → ℂ) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    letI : SeminormedAddCommGroup (Fin detectingPositive.dim → ℂ) :=
      InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
    letI : InnerProductSpace ℂ (Fin detectingPositive.dim → ℂ) :=
      InnerProductSpace.ofCore inferInstance
    letI : InnerProductSpace.Core ℂ (Fin detectingNegative.dim → ℂ) :=
      positiveHermitianCore k hk.1 hk.2.2
    letI : NormedAddCommGroup (Fin detectingNegative.dim → ℂ) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    letI : SeminormedAddCommGroup (Fin detectingNegative.dim → ℂ) :=
      InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
    letI : InnerProductSpace ℂ (Fin detectingNegative.dim → ℂ) :=
      InnerProductSpace.ofCore inferInstance
    have hV (X : LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
        (u v : Fin detectingPositive.dim → ℂ) :
        inner ℂ (actionP X u) v = inner ℂ u (actionP (compactSymplecticAdjoint X) v) :=
      hh.2.1 X u v
    have hW (X : LieAlgebra.Symplectic.sp (Fin s) ℂ)
        (u v : Fin detectingNegative.dim → ℂ) :
        inner ℂ (actionN X u) v = inner ℂ u (actionN (compactSymplecticAdjoint X) v) :=
      hk.2.1 X u v
    have hlocalAdjoint (X : endTensorLocalLie a)
        (u v : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
        inner ℂ ⁅X, u⁆ v = inner ℂ u ⁅endTensorLocalAdjoint a X, v⁆ :=
      Chamber.pairAction_adjoint actionP actionN
        compactSymplecticAdjoint compactSymplecticAdjoint hV hW X.val u v
    exact exists_irreducible_lieSubmodule_detected_of_adjoint
      (endTensorLocalAdjoint a) hlocalAdjoint K F hFK

end ClassicalFPP.SectionFive
