import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberExchangeScalar
import ClassicalFPP.SectionFourProposition45Auxiliary
import AlgebraicFPP.Symplectic.ExchangeTensorSection
import AlgebraicFPP.Symplectic.ExchangeCoefficientSupport
import AlgebraicFPP.Symplectic.ChamberWallKernel
import AlgebraicFPP.Symplectic.ChamberGallery
import AlgebraicFPP.Symplectic.ChamberDetectingFactors
import AlgebraicFPP.Symplectic.ChamberFrobeniusHighest
import AlgebraicFPP.Symplectic.ChamberExchangeUnique
import AlgebraicFPP.Symplectic.ChamberExchangeAction
import AlgebraicFPP.Symplectic.ChamberExchangeFrame
import AlgebraicFPP.Symplectic.ChamberExchangeRange
import AlgebraicFPP.Symplectic.ChamberTensorCartan
import AlgebraicFPP.Symplectic.ChamberExchangeCriterion
import AlgebraicFPP.Symplectic.ChamberExchangeTransition
import AlgebraicFPP.Symplectic.ChamberLowestKernel
import AlgebraicFPP.Symplectic.ChamberProjectedTensor
import ClassicalFPP.SectionFiveQuaternionicLowestComparison
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation

/-! A two-plane section for the compact tensor factors at an exchange root. -/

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
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance compactTensorGroup {r : ℕ} (degrees : Weight r) :
    AddCommGroup (⨂[ℂ] j : Fin r, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

section
variable {s m : ℕ}
variable (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
  (detectingNegative : CompactType (quaternionicCompactCoordinateAlgebra s))
local notation "U₁" => (Fin detectingPositive.dim → ℂ)
local notation "U₂" => (Fin detectingNegative.dim → ℂ)
local notation "act" => Chamber.detectingTensorAction detectingPositive detectingNegative

set_option maxHeartbeats 1200000 in
theorem Chamber.exchange_tensor_section
    (hs : 0 < s) (lam : Weight s) (σ : Fin s ⊕ Fin s)
    (detectingPositiveRow : Weight (s + m)) (detectingNegativeRow : Weight s)
    (hDetectingPositiveDegree : (∑ i, detectingPositiveRow i) = 1)
    (hDetectingNegativeCast : ∀ i, (detectingNegativeRow i : ℤ) = minusculeShift lam σ i)
    (hDetectingPositiveHighest : OriginalCompactFactorHighest (s + m) detectingPositive
      (minusculeRowWeight (fun i ↦ (detectingPositiveRow i : ℂ))))
    (hDetectingNegativeHighest : OriginalCompactFactorHighest s detectingNegative
      (minusculeRowWeight (fun i ↦ (detectingNegativeRow i : ℂ))))
    (f : Fin 2 ↪ Fin s) (hk : lam (f 0) ≤ 1)
    (hσ : lam (f 0) = 1 → minusculeShiftDegree σ = -1)
    (G : (U₁ ⊗[ℂ] U₂) →ₗ[ℂ] (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)))
    (hline : ∀ (i : Fin 2) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (w : U₁ ⊗[ℂ] U₂),
      G (TensorProduct.map (quaternionicCompactMatrixAction (s + m) detectingPositive.action
            (minusculeLineLieHom ((f i).castAdd m) X)) LinearMap.id w +
          TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction s detectingNegative.action
            (minusculeLineLieHom (f i) X)) w) =
        quaternionicSymmetricTensorFactorLieAction lam (f i) X (G w))
    (hhighest : ∃ w : U₁ ⊗[ℂ] U₂, w ≠ 0 ∧ G w = quaternionicResidualCoefficientHighest lam ∧
      (act) (exchangePlaneComplementTotal (f.trans (Fin.castAddEmb m)), exchangePlaneComplementTotal f) w =
        ((∑ j : ExchangePlaneComplement f, lam j.val : ℕ) : ℂ) • w) :
    HasExchangeTensorSection lam σ (f.trans (Fin.castAddEmb m)) f G (act) := by
  classical
  rcases s with _ | n
  · omega
  let s := n + 1
  rcases m with _ | residualRank
  case' zero => let m := 0
  case' succ => let m := residualRank + 1
  all_goals
    proof_checkpoint "inner plane tensor after fixing the rank"
    let positivePredecessor := match m with
      | 0 => n
      | r + 1 => s + r
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
        (Fin detectingPositive.dim → ℂ) := LieRingModule.compLieHom _
      (quaternionicCompactMatrixLieHom (s + m) detectingPositive.action)
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
        (Fin detectingPositive.dim → ℂ) := LieModule.compLieHom _
      (quaternionicCompactMatrixLieHom (s + m) detectingPositive.action)
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin s) ℂ)
        (Fin detectingNegative.dim → ℂ) := LieRingModule.compLieHom _
      (quaternionicCompactMatrixLieHom s detectingNegative.action)
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin s) ℂ)
        (Fin detectingNegative.dim → ℂ) := LieModule.compLieHom _
      (quaternionicCompactMatrixLieHom s detectingNegative.action)
    proof_checkpoint "applying highest weights to the two factors"
    refine hDetectingPositiveHighest.elim fun positiveHighest hpos ↦ ?_
    refine hDetectingNegativeHighest.elim fun negativeHighest hneg ↦ ?_
    have hpne := hpos.1
    have hpCartan := hpos.2.1
    have hpNil := hpos.2.2
    have hnne := hneg.1
    have hnCartan := hneg.2.1
    have hnNil := hneg.2.2
    have hpHighest : IsHighestWeightVector (minusculeCartan (I := Fin (s + m)))
        (minusculePositiveAlgebra positivePredecessor)
        (minusculeRowWeight (fun j ↦ (detectingPositiveRow j : ℂ))) positiveHighest := by
      refine ⟨hpne, (LieModule.mem_weightSpace _ _).mpr hpCartan, ?_⟩
      intro X hX
      exact hpNil ⟨X, (congrArg (fun L ↦ X ∈ L)
        (chosenMinusculeStandardPositiveElement_positiveAlgebra positivePredecessor)).mp hX⟩
    have hnHighest : IsHighestWeightVector (minusculeCartan (I := Fin s))
        (minusculePositiveAlgebra n)
        (minusculeRowWeight (fun j ↦ (detectingNegativeRow j : ℂ))) negativeHighest := by
      refine ⟨hnne, (LieModule.mem_weightSpace _ _).mpr hnCartan, ?_⟩
      intro X hX
      exact hnNil ⟨X, (congrArg (fun L ↦ X ∈ L)
        (chosenMinusculeStandardPositiveElement_positiveAlgebra n)).mp hX⟩
    have hDetectingTensorLieLinear :
        (exchangeTensorCompactLieAction (p := positivePredecessor) (q := n)
          (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)).toLinearMap =
            (Chamber.detectingTensorAction detectingPositive detectingNegative) :=
      exchangeTensorCompactLieAction_toLinearMap
        (p := positivePredecessor) (q := n)
        (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)
    proof_checkpoint "exchange section from matrix actions"
    refine exchange_section_of_matrix_actions
      positivePredecessor n detectingPositive detectingNegative
      detectingPositiveRow detectingNegativeRow lam σ
      hDetectingPositiveDegree hDetectingNegativeCast positiveHighest negativeHighest
      hpHighest hnHighest (f.trans (Fin.castAddEmb m)) f (lam (f 0)) (lam (f 1))
      hk rfl rfl hσ G (Chamber.detectingTensorAction detectingPositive detectingNegative) hDetectingTensorLieLinear hline hhighest

end
end ClassicalFPP.SectionFive
