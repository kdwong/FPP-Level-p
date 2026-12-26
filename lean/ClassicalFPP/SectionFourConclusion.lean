import ClassicalFPP.SectionFourEnlargedInduction
import ClassicalFPP.SectionFourConclusionAtCut

/-! The split symplectic case of Theorem 1.1. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {m : ℕ}
local notation "n" => Nat.succ m
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "B" => originalNativeFullWeightBasis n
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
    (X : HarishChandraAction (originalSymplecticCartanPair (Nat.succ m)) V)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hX : X.IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest X.compactAction δ)
    (hw : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))
    (hpacket : ∀ r, Theorem23PacketStagesStatement (originalSymplecticCartanPair r))
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hU : ∀ (f : Fin (Nat.succ m) → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |f i| = a) → ContentLevelUnitaryTheorems f a ha)

include hX hδ hw hpacket hSRV hU in
/-- The conclusion of Section 4. The general classification and standard
intertwining theorems are explicit. Both alternatives use the same
ordinary data at the central cut. -/
theorem original_sectionFourConclusion
    {paramRel : SymplecticParameterRelation} {Δ : DiscreteSeriesParameter}
    (hfine : FineCharacterStatement paramRel) (hstage : FineStagesStatement paramRel)
    (hreflect : FineReflectionStatement paramRel) (huniq : RealLineSupportUniqueness)
    (hhol : HolomorphicDiscreteSeriesStatement Δ) (hord : OrdinaryCorrespondenceStatement paramRel Δ)
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (Λ : (originalLowestPositiveCartan n μ hμ).DominantRealParameter)
    (hχ : X.HasInfinitesimalCharacter Λ.centralCharacter)
    (hno : ¬ X.HasProperWeaklyGoodRangeRealization) (hout : Λ.OutsideFPP)
    (hirr : ∀ (R : Type) [CommRing R] [HopfAlgebra ℂ R] (q : ProperThetaStableParabolic P R),
      SectionThree.GoodRangeInductionIrreducibilityStatement q) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  obtain ⟨_, ℓ, h, gap⟩ := native_absolute_gap (originalLowestPositiveCartan n μ hμ) B
    (originalNativeFull_rootSystem_range n) 0 Λ hout
  by_contra hn
  obtain ⟨F, hF, hp⟩ := original_positive_of_not_indefinite H hH hn
  obtain ⟨L, hL, hm, hs⟩ :=
    selectedMovingLines_of_proposition45 μ hμ X δ hX hδ hw hpacket hSRV hU Λ hχ hno hout
      hirr F hF hp gap
  have hi : IndefiniteOn F.toForm (X.firstNoncompactLevel D) := by
    by_cases hsign : L.SignMoves h
    · exact hs hsign
    exact enlarged_induction μ hμ X δ hX hδ hw hpacket hU
      ⟨hfine, hstage, hreflect⟩ huniq hhol hord
      F hF hp Λ hχ hout gap L hL hsign hm
  obtain ⟨_, _, w, hw', _, hneg⟩ := hi
  exact (hp w hw' (by rintro rfl; simp at hneg)).not_gt hneg

alias sectionFourConclusion := original_sectionFourConclusion

end ClassicalFPP.SectionFour
