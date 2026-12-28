import ClassicalFPP.CompactBottomLayerIncomingPairing

noncomputable section

set_option maxHeartbeats 700000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u
variable {A₀ B g₀ κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair)

local notation "MP" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "N" => Q.compactOppositeNilradical
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "ℓ" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hℓ" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "hℓ₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "JX" => relativePairProjectiveResolutionArbitrary
  (H) (MP) (Q.compactLeviTangentPair hC hB) (hM)
  (Q.compactLeviTangentPair_adjoint hC hB) hB
  (Q.compactLeviTangentPair_inclusion hC hB) (Q.compactLieAtLeviGroup_adjoint_differential hC)
  (Q.compactLeviTangentPair_full hC hB) (UM) (ℓ) (hℓ) (hℓ₁)
local notation "Zdeg" => relativeExteriorGKModule (H) (MP) (Q.compactLeviTangentPair hC hB)
  (hM) (Q.compactLeviTangentPair_adjoint hC hB) hB
  (Q.compactLeviTangentPair_inclusion hC hB) (Q.compactLieAtLeviGroup_adjoint_differential hC) Q.degree
local notation "gZ" => Q.compactBottomLayerGeneratorComoduleHom hC hB Z
local notation "Gen" => Q.compactBottomLayerIncomingCoefficient S hS hC hB j₀ hj₀ Z
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z

/-- The original standard coefficient, extended linearly over the actual
determinant tensor with the normalized inducing coefficient. -/
def compactBottomLayerIncomingLinearCoefficient : (U) →ₗ[ℂ] ((JX).complex.X Q.degree).V := by
  letI : TauCeti.Comodule ℂ B (Q.compactOppositeLeviCoefficient hC hB Z).V :=
    (Q.compactOppositeLeviCoefficient hC hB Z).coaction
  letI : TauCeti.Comodule ℂ B (UM).V := (UM).coaction
  let e : (⋀[ℂ]^Q.degree (N)) →ₗ[ℂ] (Zdeg).V :=
    (exteriorPower.map Q.degree (LieSubalgebra.toSubmodule (H)).mkQ).comp
      ((exteriorPower.map Q.degree (LieSubalgebra.incl (Q.oppositeParabolic.comap P.k.incl)).toLinearMap).comp
        (exteriorPower.map Q.degree (LieSubalgebra.incl (N)).toLinearMap))
  exact TensorProduct.map ((compactLieInducedGenerator (H) (Zdeg).action).comp e) (gZ).toLinearMap

/-- This extension retains precisely the original coefficient on every pure tensor. -/
theorem compactBottomLayerIncomingLinearCoefficient_tmul
    (w : ⋀[ℂ]^Q.degree (N)) (z : Z.V) :
    Q.compactBottomLayerIncomingLinearCoefficient S hS hC hB j₀ hj₀ Z (w ⊗ₜ[ℂ] z) = Gen w z := by
  with_unfolding_all rfl

end ClassicalFPP.ProperThetaStableParabolic
