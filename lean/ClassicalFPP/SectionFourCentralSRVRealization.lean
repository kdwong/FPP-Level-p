import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.ExternalFineLanglandsQuotient
import ClassicalFPP.SectionFourCentralPrescribedQuotient

/-! The supplied SR--V Langlands realization applied to the same central
representation in Lemma 4.4, with nonzero paired content. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

section Positive

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "I" => centralOriginalInductionGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "P" => originalSymplecticCartanPair n

/-- The SR--V quotient realization for the given central X. The real
parabolic is chosen with the parameter, the fine character occurs in the
same selected lowest type, and the actual discrete coefficient is an
irreducible Harish--Chandra module. No inner quotient premise remains. -/
theorem centralOriginal_exists_srv_ordinary_quotient
    (hSRV : (I).LanglandsRealizationStatement)
    (h23 : ABPTV.Theorem23Statement (P))
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (delta : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction delta)
    (hdelta : (originalNativeCompactWeightData n).IsHighestWeight delta
      (originalNativeCompactWeight n (fun i ↦ (mu i : ℂ)))) :
    let L := originalContentBottomLayerInput n mu hmu
      (central_signedContent_ne_zero s hpos mu hlen hform) X delta hX hlow hdelta
    ∃ J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T),
      (I).SameCompactRestrictions J ∧
      ∃ (K : OrdinaryInduction.SRV.HalfRootData J) (gamma : Representations J.cartanPair),
        OrdinaryInduction.IsFineAt gamma ((G).lambda - (G).rhoU) ∧
        J.FineOccurs gamma (L.selectedLevi h23).lowestType ∧
        (J.data.discreteCoefficient K.tau gamma).IsHarishChandra ∧
        (J.data.discreteCoefficient K.tau gamma).IsIrreducible ∧
        ∃ nu : Module.Dual ℂ (G).splitSpace, J.IsDominant nu ∧
          (∃ f : J.data.innerPrincipal gamma nu ⟶ (L.selectedLevi h23).inducing,
            Function.Surjective (Representations.linearMap f)) ∧
          OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation n) X)
            (J.data.ordinaryFrom (J.data.discreteCoefficient K.tau gamma) nu) := by
  exact (I).exists_prescribed_quotient_of_srv hSRV h23 X
    (originalContentBottomLayerInput n mu hmu
      (central_signedContent_ne_zero s hpos mu hlen hform) X delta hX hlow hdelta) rfl

end Positive

end ClassicalFPP.SectionFour
