import AlgebraicFPP.Symplectic.SplitRefinedCompact
import AlgebraicFPP.Symplectic.SplitRefinedAxis
import AlgebraicFPP.Symplectic.SplitRowCartan
import AlgebraicFPP.Symplectic.SplitMatrixReflection
import AlgebraicFPP.Symplectic.UnitarySummandInputs

/-! The character and the angular compact line on the intermediate symplectic Levi before taking its tensor factors. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1660000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


namespace LevelRefinement

open Langlands.HarishChandra
variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0) (a : ℝ) (ha : 0 < a)
local notation "G" => refineLevel F a
local notation "gm" => monotone hm a
local notation "go" => odd ho a
local notation "ht" => refine_ne_zero μ F ho hs a ha
local notation "s" => F ∘ signedContent μ
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "R" => contentTransformParabolic n μ hμ G gm go ht
local notation "C₁" => contentTransformBottomLayerCartan n μ hμ G gm go ht

local notation "c" => signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "e" => contentLocalProductAxes s a ha
local notation "η" => contentLocalTwistedWeight s a μ
local notation "t₀" => contentLevelDelta s a
local notation "r" => (contentLocalComplementSet s a).card
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "s₂" => s ∘ (e).symm ∘ Sum.inr
local notation "S" => originalRotationLeviLie r (s₂)
local notation "M" => contentLocalNativeFactorLieEquiv s a ha
local notation "P" => originalGradedLeviPair m (s₁)
local notation "Y₀" => splitRowAxis (s) a ha
local notation "l" => ((n + 1 : ℕ) : ℝ)
local notation "Λ" => Module.Dual ℂ (originalNativeFullCartan n)
local notation "ω" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "Ξ" => originalNativeFullWeightBasis n
local notation "σ" => signedLevelIndex (s) a ha
open RealFineSupport

theorem refined_inputs {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D)
    (Z : Representations.{0} (R).leviPair)
    (τ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (t)))
    (ζ : (C₁).Weight) (hl : (C₁).IsLeviLowest Z τ ζ)
    (hz : ζ + (C₁).noncompactShift = (ω))
    (Φ : (Λ)) (hr : ∀ i, ((Ξ).repr Φ i).im = 0)
    (hlabel : d.LabelledCharacter
      (fun j ↦ (signedPair (c) (fun i ↦ ((Ξ).repr Φ i).re) ((σ) j)).2 + (t₀)))
    (hχ : (R).HasLeviInfinitesimalCharacter Z (@Sub.sub (Λ) inferInstance Φ (R).rhoU)) :
    B.HasAngularLine (l) (Z.action.comp ((refinedBlockProduct μ hμ F hm ho a ha hC hd hw B).toLieHom.comp (LieHom.inl ℂ B.levi (S)))) ∧
    B.HasBlockCharacter (l) (Z.action.comp ((refinedBlockProduct μ hμ F hm ho a ha hC hd hw B).toLieHom.comp (LieHom.inl ℂ B.levi (S)))) := by
  letI : IsLieAbelian (R).C.h := original_full_cartan_abelian n
  have haxis := refined_axis μ hμ F hm ho hs a ha hC hd hw B
  have hwt := refined_angular μ hμ F hm ho hs a ha d hd hw ζ hz
  refine ⟨B.angular_of_cartan (C₁) (refinedBlockProduct μ hμ F hm ho a ha hC hd hw B)
    (Y₀) haxis Z τ ζ hl.1 hl.2.1 (l) hwt ?_ (refined_compact_include μ hμ F hm ho a ha hC hd hw B),?_⟩
  · intro Y hY i k hn
    have he := refined_compact_entry μ hμ F hm ho a ha hC hd hw B Y hY i k hn
    exact (congrFun hwt i).trans ((congrArg (fun z : ℝ ↦ (z : ℂ) - ((l) : ℂ)) he).trans
      (congrFun hwt k).symm)
  exact B.block_of_cartan (C₁) (refinedBlockProduct μ hμ F hm ho a ha hC hd hw B) (Y₀) haxis
    Z _ hχ (l) (refined_inducing μ hμ F hm ho hs a ha d hd hw Φ hr hlabel)

end LevelRefinement
end ClassicalFPP.SectionFour
