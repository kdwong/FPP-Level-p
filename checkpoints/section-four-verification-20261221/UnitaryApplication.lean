import ClassicalFPP.SectionFourResults
import ClassicalFPP.SectionThreeUnitary

/-! Application of Theorems 3.1 and 3.2 on the signed content factors of Proposition 4.3. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFour

section
variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "P" => originalGradedLeviPair (p + q) (c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl)

/-- The two signature statements on this very factor follow from the
standard unitary hypotheses of Section 3. -/
theorem contentLevelUnitary_of_sectionThree
    (hc : Nonempty (ContentLevelUnitaryClassification c a ha))
    (hu : ∀ (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard → F.UnitaryInputs) : ContentLevelUnitaryTheorems c a ha :=
  ⟨hc, standardUnitaryTheorem31 hu,
    standardUnitaryTheorem32 (fun F C h ↦ (hu F C h).toBoundaryInputs)⟩
end

#print axioms contentLevelUnitary_of_sectionThree

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {m : ℕ}
local notation "n" => Nat.succ m
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
    (X : HCModule (originalSymplecticCartanPair (Nat.succ m)) V)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hX : X.IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest X.compactAction δ)
    (hw : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))
    (hproper : ∀ r, ProperParabolicBottomLayerStatement (originalSymplecticCartanPair r))
    (hpacket : ∀ r, Theorem23PacketStagesStatement (originalSymplecticCartanPair r))
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hU : ∀ (f : Fin (Nat.succ m) → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |f i| = a) →
      let p := (contentLevelIndexSet f a).card
      let q := (contentLevelIndexSet f (-a)).card
      let L := originalGradedLeviPair (p + q) (f ∘ (contentLocalProductAxes f a ha).symm ∘ Sum.inl)
      Nonempty (ContentLevelUnitaryClassification f a ha) ∧
        ∀ (F : UnitarySignatureContext L p q) (C : UnitaryMatrixCoordinates F),
          C.IsStandard → F.UnitaryInputs)

include hX hδ hw hproper hpacket hSRV hU in
/-- The split symplectic conclusion with the hypotheses of the unitary proofs
in Section 3. Both signature assertions are deductions. -/
theorem sectionFourConclusion_of_sectionThree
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
    IndefiniteOn H.toForm (X.firstNoncompactLevel D) :=
  original_sectionFourConclusion μ hμ X δ hX hδ hw hproper hpacket hSRV
    (fun c a ha hc ↦ contentLevelUnitary_of_sectionThree c a ha (hU c a ha hc).1 (hU c a ha hc).2)
    hfine hstage hreflect huniq hhol hord H hH Λ hχ hno hout hirr

#print axioms sectionFourConclusion_of_sectionThree

end ClassicalFPP.SectionFour
