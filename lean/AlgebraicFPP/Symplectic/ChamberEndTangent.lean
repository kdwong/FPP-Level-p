import AlgebraicFPP.Symplectic.ChamberTensorTangent
import AlgebraicFPP.Symplectic.ChamberEndBlocks

/-! Tangent action on the two compact factors at an end wall. -/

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


variable {n m : ℕ}
variable (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra ((n + 1) + m)))
    (detectingNegative : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)))
    (hprod : SectionFour.IsRationalProductCompactType detectingPositive detectingNegative τ)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

theorem hEndChamberVectorPositiveAction (a : QuaternionicOrdinaryChamber (n + 1))
    (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
    letI := τ.action
    TauCeti.Comodule.coactComponent
        (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) (quaternionicFirstEndCompactTangent n m
          ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0))))
        (chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a w) =
      chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a
        ((detectingTensorAction detectingPositive detectingNegative) (endTensorLocalHom m a (X, 0)) w) := by
  letI := τ.action
  let Z := quaternionicFirstEndCompactTangent n m
    ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0))
  have hZ : quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1) Z =
      (quaternionicFirstEndPositiveCompactHom n m X, 0) := by
    exact (hFirstEndCompactPair (n := n) (m := m) X 0).trans (Prod.ext rfl (quaternionicFirstEndNegativeCompactHom n).map_zero)
  let P := symplecticCoordinateLieEquiv (positiveChamberPermutation m a)
  let Q := symplecticCoordinateLieEquiv a.1
  have hp : P.symm (quaternionicFirstEndPositiveCompactHom n m X) =
      endTensorPositiveBlocks m a (X, 0) :=
    (congrArg P.symm (hEndTensorPositivePermutation a X).symm).trans (P.symm_apply_apply _)
  have hn : exchangeSignLieEquiv (Fin (n + 1)) (Q.symm 0) = 0 :=
    (congrArg (exchangeSignLieEquiv (Fin (n + 1))) Q.symm.map_zero).trans (map_zero _)
  have hpair : chamberPullbackCompact m a (quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1) Z) =
      endTensorLocalHom m a (X, 0) :=
    by
      refine (congrArg (chamberPullbackCompact m a) hZ).trans ?_
      rw [hEndTensorLocalPositivePair]
      exact Prod.ext hp hn
  have ht := hChamberTensorTangent detectingPositive detectingNegative τ hprod a
  have hw := ht Z w
  exact hw.trans (congrArg (fun B ↦ chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a ((detectingTensorAction detectingPositive detectingNegative) B w)) hpair)
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

theorem hEndChamberVectorNegativeAction (a : QuaternionicOrdinaryChamber (n + 1))
    (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
    letI := τ.action
    TauCeti.Comodule.coactComponent
        (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) (quaternionicFirstEndCompactTangent n m
          ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (0, Y))))
        (chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a w) =
      chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a
        ((detectingTensorAction detectingPositive detectingNegative) (endTensorLocalHom m a (0, exchangeSignLieEquiv (Fin 1) Y)) w) := by
  letI := τ.action
  let Z := quaternionicFirstEndCompactTangent n m
    ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (0, Y))
  have hZ : quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1) Z =
      (0, quaternionicFirstEndNegativeCompactHom n Y) := by
    exact (hFirstEndCompactPair (n := n) (m := m) 0 Y).trans (Prod.ext (quaternionicFirstEndPositiveCompactHom n m).map_zero rfl)
  let P := symplecticCoordinateLieEquiv (positiveChamberPermutation m a)
  let Q := symplecticCoordinateLieEquiv a.1
  have hp : P.symm 0 = endTensorPositiveBlocks m a (0, 0) :=
    P.symm.map_zero.trans (endTensorPositiveBlocks m a).map_zero.symm
  have hn : Q.symm (quaternionicFirstEndNegativeCompactHom n Y) =
      endTensorNegativeBlocks a (Y, 0) :=
    (congrArg Q.symm (hEndTensorNegativePermutation a Y).symm).trans (Q.symm_apply_apply _)
  have hpair : chamberPullbackCompact m a (quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1) Z) =
      endTensorLocalHom m a (0, exchangeSignLieEquiv (Fin 1) Y) :=
    (congrArg (chamberPullbackCompact m a) hZ).trans
      (Prod.ext hp ((congrArg (exchangeSignLieEquiv (Fin (n + 1))) hn).trans (hEndTensorNegativeSign a Y)))
  have ht := hChamberTensorTangent detectingPositive detectingNegative τ hprod a
  have hw := ht Z w
  exact hw.trans (congrArg (fun B ↦ chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a ((detectingTensorAction detectingPositive detectingNegative) B w)) hpair)

end ClassicalFPP.SectionFive.Chamber
