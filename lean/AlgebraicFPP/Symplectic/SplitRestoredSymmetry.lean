import AlgebraicFPP.Symplectic.SplitFibreSymmetry
import AlgebraicFPP.Symplectic.SplitLeviReflection

/-! The nonzero part of the fine parameter, with the radical
half-sum restored and the negative row reversed. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

open Langlands.HarishChandra SectionSix
variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ id monotone_id (fun _ ↦ rfl) hc
local notation "𝒞" => contentTransformBottomLayerCartan n μ hμ id monotone_id (fun _ ↦ rfl) hc
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "K" => pairCharacterCartanShift (Q) (χ)
local notation "ξ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "P" => originalSymplecticCartanPair n
local notation "ω" => contentTransformTwistedWeight n μ hμ id monotone_id (fun _ ↦ rfl) hc (𝒞) μ
local notation "B" => originalNativeFullWeightBasis n
variable {X : HC.{0} (splitSymplecticPresentation n).pair}
  {ξ₀ : Module.Dual ℂ (originalNativeCompactCartan n)}
  (Z : ABPTV.CorrespondingLeviDatum
    (contentTransformBottomLayerCartan n μ hμ id monotone_id (fun _ ↦ rfl) hc) X
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) ξ₀)
local notation "v" => (B).repr (Z.parameter + (Q).rhoU)


theorem selected_signed_symmetry :
    SymmetricDifferences (fun j ↦ |c j|) (RealFineSupport.signedExcess c (fun j ↦ ((v) j).re)) := by
  apply RealFineSupport.symmetric_of_levels c (v)
  intro a ha hn
  obtain ⟨π,hπ⟩ := selected_level_reflection μ hμ hc Z a ha
  exact ⟨contentLocalNativeHeightOrder c a ha μ hμ,π,hπ⟩

end ClassicalFPP.SectionFour
