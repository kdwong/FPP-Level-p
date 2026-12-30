import AlgebraicFPP.Symplectic.ChamberProjectedTensor
import AlgebraicFPP.Symplectic.ChamberBlockOrder
import AlgebraicFPP.Symplectic.ChamberEndCoordinates
import AlgebraicFPP.Symplectic.ChamberJointHighest
import AlgebraicFPP.Symplectic.ChamberTensorResidual

/-! The projected tensor is killed by the residual Cartan. -/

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
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)
local notation "Ray" => Set.Ici (0 : ℝ)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {lam : Weight (n + 1)}

private local instance chamberLocalTensorGroup (degrees : Weight (n + 1)) :
    AddCommGroup (⨂[ℂ] j : Fin (n + 1), Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "regPrm" => quaternionicResidualRegularParameters (n + 1)
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates (n + 1) m regPrm
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair (n + 1) m regPrm).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation (n + 1) m regPrm


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

variable (F : QuaternionicDeformationParameters (n + 1) m lam) (t : Set.Ici (0 : ℝ))
local notation "chamberFamily" => quaternionicChamberStandardFamily (n + 1) m lam F.exponentsAt

variable (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra ((n + 1) + m)))
    (detectingNegative : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)))
    (hprod : SectionFour.IsRationalProductCompactType detectingPositive detectingNegative τ)

variable
    (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Set.Ici (0 : ℝ)) (a : QuaternionicOrdinaryChamber (n + 1)) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)) V),
        letI := c
        letI := (quaternionicChamberStandardFamily (n + 1) m lam F.exponentsAt u.val a).coaction
        ∀ (f g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)) V (quaternionicChamberStandardFamily (n + 1) m lam F.exponentsAt u.val a).V),
          (∀ z, quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) a (f z) =
            quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) a (g z)) → f = g)



theorem hEndResidualCartanOriginal (a : QuaternionicOrdinaryChamber (n + 1)) (j : Fin m) :
    endTensorLocalHom m a
        (endPositiveStandardEquiv m (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val, 0) =
      ((minusculeDiagonal (Pi.single (j.natAdd (n + 1)) (1 : ℂ))).val, 0) := by
  have he : (finCongr (Nat.add_comm m 1)) j.succ = j.natAdd 1 := by
    apply Fin.ext
    change j.val + 1 = 1 + j.val
    omega
  have hpositive :
      endTensorPositiveBlocks m a
        (endPositiveStandardEquiv m (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val, 0) =
        (minusculeDiagonal (Pi.single (j.natAdd (n + 1)) (1 : ℂ))).val := by
    change symplecticCoordinateLieEquiv
      ((quaternionicFirstEndPositiveIndices n m).trans (positiveChamberPermutation m a).symm)
        (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin n)
          (symplecticCoordinateLieEquiv (finCongr (Nat.add_comm m 1))
            (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val, 0)) = _
    rw [hSymplecticCoordinateDiagonalSingle, he, hEndFirstSingleBlock]
    have hind : ((quaternionicFirstEndPositiveIndices n m).trans
        (positiveChamberPermutation m a).symm) (.inl (j.natAdd 1)) = j.natAdd (n + 1) := by
      change (positiveChamberPermutation m a).symm
        (quaternionicFirstEndPositiveIndices n m (.inl (j.natAdd 1))) = _
      rw [quaternionicFirstEndPositiveIndices_residual]
      exact (positiveChamberPermutation m a).injective
        (((positiveChamberPermutation m a).apply_symm_apply _).trans
          (hPositiveChamberPermutationResidual (m := m) a j).symm)
    rw [hind]
  rw [hEndTensorLocalPositivePair, hpositive]

theorem hEndFrobeniusResidualCartan (a : QuaternionicOrdinaryChamber (n + 1)) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
      (j : Fin m) (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
      endTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f
        ((detectingTensorAction detectingPositive detectingNegative) (endTensorLocalHom m a
          (endPositiveStandardEquiv m (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val, 0)) w) = 0 := by
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  intro f j w
  rw [hEndResidualCartanOriginal, hTensorPositiveAction]
  have h := hChamberTensorResidualLine F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f j (TauCeti.slFinTwoBasis ℂ 2) w
  rw [minusculeLineLieHom_basis] at h
  exact (congrArg (endCoefficientProjection lam a) h).trans (map_zero _)

end ClassicalFPP.SectionFive.Chamber
