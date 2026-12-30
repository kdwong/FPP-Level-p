import SharedGK.Modules.Basic
import ClassicalFPP.OriginalCompactQuotientHighestWeight
import ClassicalFPP.LeviHighestWeightComparison
import ClassicalFPP.NoncompactDeterminantHighestWeight

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification

local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)

/-- The actual original compact nilradical quotient is rationally
isomorphic to the prescribed determinant-twisted Levi type. No quotient
isomorphism, spectral assertion, or Hermitian form is assumed. -/
theorem originalCompactType_nilradical_equiv_determinantTwist
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic (P) B) (C : BottomLayerCartan (D) Q)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (c : Fin (n + 1) → ℝ) (hc : Antitone c)
    (hG : (Q.grading : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) =
      originalNativeParameterElement (n + 1) c)
    (ν : Fin (n + 1) → ℤ)
    (hδ : (D).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))))
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ)) =
      ξ + C.noncompactShift) :
    let T := (P).compactTypeGKModule C.ambientPoints δ
    let OT := Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints T
    let W := Q.CompactOppositeNilradicalCoinvariants C.ambientPoints C.leviPoints OT
    let σ := characterTwistLeviType
      (Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints) τ
    letI := Q.compactOppositeNilradicalCoinvariantCoaction C.ambientPoints C.leviPoints OT
    letI := σ.action
    ∃ e : W ≃ₗ[ℂ] (Fin σ.dim → ℂ),
      (e.toLinearMap.rTensor B).comp (TauCeti.Comodule.coact (R := ℂ) (C := B)) =
        (TauCeti.Comodule.coact (R := ℂ) (C := B)).comp e.toLinearMap := by
  let T := (P).compactTypeGKModule C.ambientPoints δ
  let OT := Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints T
  let W := Q.CompactOppositeNilradicalCoinvariants C.ambientPoints C.leviPoints OT
  letI := Q.compactOppositeNilradicalCoinvariantCoaction C.ambientPoints C.leviPoints OT
  let σ := characterTwistLeviType
    (Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints) τ
  letI := σ.action
  let μ := originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))
  have hs : Nontrivial W ∧ ∀ S : TauCeti.Subcomodule ℂ B W, S = ⊥ ∨ S = ⊤ :=
    originalCompactType_nilradical_simple_of_parameter n Q C.ambientPoints C.leviPoints
      δ C.ambientConnected c hc hG ν hδ
  have hW : C.HasLeviHighestWeight (inferInstance : TauCeti.Comodule ℂ B W) μ :=
    originalCompactType_nilradical_highest_of_parameter n Q C δ c hc hG ν hδ
  have hσ : C.IsLeviHighestWeight σ μ :=
    (congrArg (fun a ↦ C.IsLeviHighestWeight σ a) hshift).mpr
      ((Q.noncompactDeterminantTwist_highestWeight_iff C τ ξ).mpr hτ)
  exact C.exists_rationalEquiv_of_same_leviHighestWeight hs σ.simple μ hW hσ

end ClassicalFPP.SectionFour
