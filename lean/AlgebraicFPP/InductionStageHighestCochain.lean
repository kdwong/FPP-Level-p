import AlgebraicFPP.HighestGradeLift
import AlgebraicFPP.GradedCoefficientContraction

/-! A nonzero cochain on a prescribed maximal line. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule RationalCoinduction
namespace InductionStage
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  [FiniteDimensional ℂ g] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (Q : InductionStage P B)
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "Res" => P.compactRestrictionFunctor
local notation:max "Eᶜ" n:arg => ⋀[ℂ]^n Q.compactDirections

/-- Lift a common maximal coefficient through the parabolic
evaluation. The compact cochain obtained this way is nonzero. -/
theorem highest_cochain
    (U : Representations.{0} Q.parabolicPair)
    (hconn : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (hs : Function.Surjective
      (inducingEvaluation Q.parabolic U Q.ambientPresentation.preservesBracket))
    {V : Type} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
    [FiniteDimensional ℂ V] (H : AlgebraicGroupLieAlgebra ℂ B)
    (hc : ∀ D : AlgebraicGroupLieAlgebra ℂ B, ⁅H,D⁆ = 0)
    {s : ℂ} {v : V} (h : HighestGrade (RationalComodule.lieAction (B := B) V H) s v)
    (hv : v ≠ 0) (w : U.V) (hw : w ≠ 0)
    (he : ∀ D, ∃ c : ℂ, RationalComodule.lieAction (B := B) V D v = c • v ∧
      U.action (Q.parabolicPair.inclusion D) w = c • w) :
    letI := (Q.coinduction.obj U).coaction
    ∃ z : Hom ℂ B V (Q.coinduction.obj U).V, z ≠ 0 := by
  let Y := Q.coinduction.obj U
  letI := Y.coaction
  letI := U.coaction
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.ambientPair.inclusion.toLinearMap
      Q.ambientPresentation.injective
  let ε : Hom ℂ B Y.V U.V :=
    ⟨inducingEvaluation Q.parabolic U Q.ambientPresentation.preservesBracket,
      (inducingEvaluation_intertwines Q.parabolic U Q.ambientPresentation.preservesBracket).2.symm⟩
  obtain ⟨F,hF⟩ := HighestGrade.lift_quotient
    Q.ambientPresentation.separates Q.ambientPresentation.linearReductivity hconn
    ε hs H hc h hv w (by
      intro D
      obtain ⟨c,hc',hd⟩ := he D
      refine ⟨c,hc',?_⟩
      exact (LinearMap.congr_fun (U.differential D) w).symm.trans hd)
  refine ⟨F,fun e ↦ hw ?_⟩
  subst F
  exact hF.symm.trans (map_zero ε)

end InductionStage

end ClassicalFPP
