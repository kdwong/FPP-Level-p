import ClassicalFPP.SectionFourCentralOrdinaryCartanProjection
import ClassicalFPP.SectionFourCentralOrdinaryCartanPairCompatibility
import ClassicalFPP.SectionFourCentralOrdinaryTraceVanishing

/-! The actual full compact restrictions in the two orders of induction. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "Q" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "N" => centralOriginalOrdinaryNormalizedData_actual
  s hs hpos μ hμ hlen hform
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform

/-- Restricting the original compact group through the content Levi and
through the ordinary split stabilizer gives the same morphism to the full
common compact stabilizer, including its disconnected components. -/
theorem centralOriginalOrdinaryComparison_compact_maps :
    (centralOriginalCommonLeviComplexRestriction s hs μ).comp (Q).restriction =
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).comp
        (N).parabolicData.compact.coordinate := by
  change (centralOriginalCommonLeviComplexRestriction s hs μ).comp
      (compactLeviComplexRestriction n (signedContent μ)) =
    (centralOriginalCommonOrdinaryComplexRestriction s hs μ).comp
      (centralOriginalOrdinaryComplexRestriction s hs)
  exact (centralOriginalCommonLeviComplex_comp s hs μ).trans
    (centralOriginalCommonOrdinaryComplex_comp s hs μ).symm

/-- The compact restriction of the actual outer normalized ordinary
parabolic is surjective. -/
theorem centralOriginalOrdinaryComparison_outer_surjective :
    Function.Surjective (N).parabolicData.compact.coordinate :=
  centralOriginalOrdinaryComplexRestriction_surjective s hs

/-- The restriction from the ordinary compact stabilizer to the common
compact stabilizer is surjective, without discarding finite components. -/
theorem centralOriginalOrdinaryComparison_cartan_surjective :
    Function.Surjective (centralOriginalCommonOrdinaryComplexRestriction s hs μ) :=
  centralOriginalCommonOrdinaryComplexRestriction_surjective s hs μ

/-- The outer restriction has precisely the ideal fixing the real split
element, on the full original compact group. -/
theorem centralOriginalOrdinaryComparison_outer_kernel :
    RingHom.ker (N).parabolicData.compact.coordinate.toAlgHom.toRingHom =
      OrdinaryInduction.SRV.vectorFixingIdeal
        ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
        ((1 : ℂ) ⊗ₜ[ℝ] (G).realSplit) :=
  centralOriginalOrdinaryRelative_compact_kernel s hs hpos μ hμ hlen hform

/-- The composite restriction has exactly the sum of the ideals fixing
the real split element and the original compact grading. -/
theorem centralOriginalOrdinaryComparison_cartan_kernel :
    RingHom.ker
        ((centralOriginalCommonOrdinaryComplexRestriction s hs μ).comp
          (N).parabolicData.compact.coordinate).toAlgHom.toRingHom =
      OrdinaryInduction.SRV.vectorFixingIdeal
          ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
          ((1 : ℂ) ⊗ₜ[ℝ] (G).realSplit) ⊔
        OrdinaryInduction.SRV.vectorFixingIdeal
          ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
          ((Q).grading : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := by
  change RingHom.ker
      ((centralOriginalCommonOrdinaryComplexRestriction s hs μ).comp
        (centralOriginalOrdinaryComplexRestriction s hs)).toAlgHom.toRingHom =
    OrdinaryInduction.SRV.vectorFixingIdeal
        ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
        (centralRegularComplexSplit s hs) ⊔
      OrdinaryInduction.SRV.vectorFixingIdeal
        ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
        (originalNativeParameterElement n (signedContent μ))
  rw [centralOriginalCommonOrdinaryComplex_comp]
  exact centralOriginalCommonComplexRestriction_kernel s hs μ

end ClassicalFPP.SectionFour
