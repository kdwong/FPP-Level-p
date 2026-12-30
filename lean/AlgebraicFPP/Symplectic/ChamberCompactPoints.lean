import AlgebraicFPP.Symplectic.ChamberBlockOrder
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFrobeniusProductAction
import ClassicalFPP.SectionFiveQuaternionicCompactFactorPoints
import ClassicalFPP.SectionFiveQuaternionicRankOneRestriction

/-! Compact reordering and its covariance on the inducing subgroup. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ}
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Ray" => Set.Ici (0 : ℝ)

abbrev chamberCompactReordering (m : ℕ) (a : QuaternionicOrdinaryChamber s) :
    WithConv ((ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) →ₐ[ℂ] ℂ) :=
  WithConv.toConv (quaternionicCompactProductComplexEval (s + m) s
    (endQuaternionSymplecticHom (s + m) ((chamberPositiveElement m) a))
    (endQuaternionSymplecticHom s (chamberNegativeElement a)))

theorem hFirstEndCompactReordering (a : QuaternionicOrdinaryChamber s) :
    (chamberCompactReordering m) (quaternionicFirstEndChamber s a) = (chamberCompactReordering m) a := rfl

theorem hChamberCompactReorderingPositive (a : QuaternionicOrdinaryChamber s) :
    quaternionicCompactLeftPoint (s + m) s ((chamberCompactReordering m) a).ofConv =
      endQuaternionSymplecticHom (s + m) ((chamberPositiveElement m) a) := by
  apply Subtype.ext
  exact quaternionicCompactLeftPoint_eval (s + m) s _ _

theorem hChamberCompactReorderingNegative (a : QuaternionicOrdinaryChamber s) :
    quaternionicCompactRightPoint (s + m) s ((chamberCompactReordering m) a).ofConv =
      endQuaternionSymplecticHom s (chamberNegativeElement a) := by
  apply Subtype.ext
  exact quaternionicCompactRightPoint_eval (s + m) s _ _

abbrev inducingCompactPoint (s m : ℕ) := (complexMatrixPoint s m).comp (quaternionicOrdinaryCompactProductHom s m ℂ)

theorem hInducingCompactPoint
    (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ) :
    ((inducingCompactPoint s m) q).ofConv =
      (quaternionicOrdinaryCompactProductEval s m (quaternionicResidualRegularParameters s) q).comp
        (quaternionicLieCentralizerRestriction (s + m) s
          ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
            (quaternionicResidualRegularParameters s))).hom.toAlgHom := by
  change ((complexMatrixPoint s m) (quaternionicOrdinaryCompactProductHom s m ℂ q)).ofConv = _
  rw [hComplexMatrixPoint]
  exact (quaternionicOrdinaryCompactProductEval_comp_restriction s m q).symm

theorem hChamberCompactReorderingProduct (a : QuaternionicOrdinaryChamber s)
    (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ) :
    (chamberCompactReordering m) a * (inducingCompactPoint s m) q =
      (inducingCompactPoint s m) (fun j ↦ q.1 (a.1.symm j), q.2) * (chamberCompactReordering m) a := by
  have ha : (chamberCompactReordering m) a = (complexMatrixPoint s m)
      (endQuaternionSymplecticHom (s + m) ((chamberPositiveElement m) a),
        endQuaternionSymplecticHom s (chamberNegativeElement a)) :=
    (hComplexMatrixPoint _ _).symm
  rw [ha]
  change (complexMatrixPoint s m) _ * (complexMatrixPoint s m) _ = (complexMatrixPoint s m) _ * (complexMatrixPoint s m) _
  rw [← (complexMatrixPoint s m).map_mul, ← (complexMatrixPoint s m).map_mul]
  apply congrArg (complexMatrixPoint s m)
  apply Prod.ext
  · exact hChamberPositiveProduct a q
  · exact hChamberNegativeProduct a q

end ClassicalFPP.SectionFive.Chamber
