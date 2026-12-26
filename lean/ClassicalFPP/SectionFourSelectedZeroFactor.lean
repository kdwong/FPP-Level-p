import ClassicalFPP.SectionFourZeroFactorLowest
import ClassicalFPP.SectionFourZeroGradeTransport
import ClassicalFPP.SectionFourZeroPrescribedWeight
import ClassicalFPP.SectionFourAdaptedLeviForm

/-! The prescribed lowest type of the same selected residual symplectic representation. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n) (originalContentParabolic n μ hμ hc))
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : HarishChandraAction (originalSymplecticCartanPair n) V)
  (I : BottomLayerInput C X) (h23 : Theorem23Statement (originalSymplecticCartanPair n))
local notation "Z" => I.selectedLevi h23
local notation "c" => signedContent μ
local notation "e" => zeroContentProductAxes c
local notation "c₀" => c ∘ (e).symm ∘ Sum.inr
local notation "r" => (contentLevelIndexSet c 0).card
local notation "Q" => originalContentParabolic n μ hμ hc

/-- The genuine tensor factors of the untwisted selected fine Levi;
the second factor is exactly the zero-content factor. -/
abbrev OriginalContentSelectedZeroFactors :=
  LeviTensorFactors c (e)
    (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
    ((Q).leviPairConjugation C.realAdjoint) (Z).inducing
local notation "Factors" => OriginalContentSelectedZeroFactors n μ hμ hc C X I h23

/-- The actual selected residual factor exists, with the exact rational
and differentiated tensor actions. -/
theorem originalContentSelectedZero_factors_exist
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate) : Nonempty (Factors) := by
  obtain ⟨b, hb⟩ := (BottomLayerInput.selectedLevi_hermiticity I h23).mp ⟨H, hH⟩
  exact originalAdaptedLevi_factors_exist μ hμ c hc (originalContentGrading_adapted n μ hμ)
    (e) _ (zeroContentProductAxes_abs_disjoint c) C.realAdjoint
    (Z).inducing (Z).irreducible ((Z).inducing.admissible (Z).harishChandra) b hb

/-- The existing prescribed full-Levi minimum determines a lowest type
of the SAME residual representation, with the exact zero-fibre row.
Neither residual occurrence nor residual minimality is a hypothesis. -/
theorem originalContentSelectedZero_prescribed_lowest
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (S : Factors) :
    ∃ δ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsLowest
        (zeroGradeHarishChandraAction (c₀) (zeroContentProductAxes_zero_grading c)
          S.W S.W_harishChandra).compactAction δ ∧
      (originalNativeCompactWeightData r).IsHighestWeight δ
        (originalNativeCompactWeight r (fun i ↦ (zeroContentFibreWeight μ i : ℂ))) := by
  have hminimum := originalContent_zeroFactor_lowest
    (U := S.Y.V) (W := S.W.V) n μ hμ hc C
    S.Y.coaction S.W.coaction (Z).inducing S.E S.E_bijective
    (Z).lowestType (Z).lowestWeight (Z).lowest
  obtain ⟨σ, _, hlow, hhighest⟩ := hminimum
  refine ⟨zeroGradeCompactType (c₀) (zeroContentProductAxes_zero_grading c) σ, ?_, ?_⟩
  · exact Eq.mpr (congrArg (fun d ↦ (originalNativeCompactWeightData r).IsLowest d
      (zeroGradeCompactType (c₀) (zeroContentProductAxes_zero_grading c) σ))
        (zeroGradeHarishChandraAction_compactAction (c₀) (zeroContentProductAxes_zero_grading c)
          S.W S.W_harishChandra)) hlow
  · have hshift : originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) =
        (Z).lowestWeight + C.noncompactShift := hI.symm.trans (Z).weight_shift
    have hw : originalNativeCompactWeightCoordinates n (Z).lowestWeight ∘ (e).symm ∘ Sum.inr =
        (fun i ↦ (zeroContentFibreWeight μ i : ℂ)) := by
      funext i
      rw [Function.comp_apply, Function.comp_apply, zeroContentProductAxes_zero]
      exact originalContent_zero_prescribed_coordinates n μ hμ hc C (Z).lowestWeight hshift i
    exact Eq.mp (congrArg (fun α ↦ (originalNativeCompactWeightData r).IsHighestWeight
      (zeroGradeCompactType (c₀) (zeroContentProductAxes_zero_grading c) σ)
      (originalNativeCompactWeight r α)) hw) hhighest

end ClassicalFPP.SectionFour
