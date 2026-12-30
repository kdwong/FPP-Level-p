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

/-! Triviality of the positive symplectic action on the lowest compact type. -/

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

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

set_option maxHeartbeats 850000 in
theorem end_lowest_action (n m : ℕ)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n+1+m) (n+1)) V]
    (hd : ∀ (Z : AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n+1+m) (n+1))),
      ((quaternionicCompactProductDefiningLieEquiv (n+1+m) (n+1)) Z).2 = 0 →
      ∀ v : V, TauCeti.Comodule.coactComponent
        (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n+1+m) (n+1)) Z) v = 0)
    (S : Representations.{0}
      (originalQuaternionicSymplecticCartanPair (n+1+m) (n+1)).pairCoordinates)
    (f : letI := S.coaction; TauCeti.Comodule.Hom ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n+1+m) (n+1)) V S.V)
    (X : LieAlgebra.Symplectic.sp (Fin (1+m)) ℂ) (v : V) :
    letI := S.coaction
    S.action (quaternionicFirstEndInclusion (n+1) m (Nat.succ_pos n)
      (quaternionicCompactOriginalTangentInclusion (1+m) 1
        ((quaternionicCompactProductDefiningLieEquiv (1+m) 1).symm (X, 0)))) (f v) = 0 := by
  letI := S.coaction
  let Z := (quaternionicCompactProductDefiningLieEquiv (1+m) 1).symm (X, 0)
  have hz : ((quaternionicCompactProductDefiningLieEquiv (n+1+m) (n+1))
      (quaternionicFirstEndCompactTangent n m Z)).2 = 0 :=
    (congrArg Prod.snd (Chamber.hFirstEndCompactPair (n := n) (m := m) X 0)).trans
      (quaternionicFirstEndNegativeCompactHom n).map_zero
  exact (quaternionicFirstEndCompactMap_intertwines n m S f Z v).trans
    ((congrArg f.toLinearMap (hd (quaternionicFirstEndCompactTangent n m Z) hz v)).trans
      (map_zero f.toLinearMap))


set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1230000 in
theorem end_lowest_on_type (n m : ℕ) (lam : Weight (n + 1))
    (hs : 0 < n + 1)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)))
    (hδ : (originalQuaternionicCompactWeightData (n + 1 + m) (n + 1)).IsHighestWeight δ
      (originalQuaternionicRowWeight (n + 1 + m) (n + 1) (0 : Weight (n + 1 + m)) lam)) :
    ∀ (Z : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n+1+m) (n+1))),
      ((quaternionicCompactProductDefiningLieEquiv (n+1+m) (n+1)) Z).2 = 0 →
      ∀ v : Fin δ.dim → ℂ, letI := δ.action
        TauCeti.Comodule.coactComponent
          (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n+1+m) (n+1)) Z) v = 0 := by
  refine (originalQuaternionic_zero_left_factor_of_pos (n+1+m) n
    (Nat.add_pos_left hs m) δ lam hδ).elim fun neg hη ↦ ?_
  refine hη.2.elim fun e he ↦ ?_
  exact Chamber.hLowestPositiveDifferential (s := n+1) (m := m) (δ := δ)
    (lowestNegativeType := neg) (lowestNegativeCoordinates := e) he

end ClassicalFPP.SectionFive
