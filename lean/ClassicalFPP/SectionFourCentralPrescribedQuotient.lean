import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralDiscreteCoefficient

/-! The prescribed central quotient with the unchanged continuous inducing parameter. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "I" => centralOriginalInductionGeometry s hs hpos μ hμ hlen hform
local notation "K" => centralOriginalHalfRootData s hs hpos μ hμ hlen hform
local notation "P" => originalSymplecticCartanPair n
local notation "C" => originalContentBottomLayerCartan n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "ω" => originalNativeCompactWeight n

/-- Under the separately supplied SR--V Theorem 4.3, a given fine
principal-series quotient of the selected Levi module yields a quotient
onto the same prescribed module, with exactly the same split character. -/
theorem centralOriginal_prescribed_quotient_of_srv43
    (h43 : (K).Theorem43QuotientStatement)
    (h23 : ABPTV.Theorem23Statement (P))
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
      (ω (fun i ↦ (μ i : ℂ))))
    (γ : Representations (I).cartanPair)
    (hγ : OrdinaryInduction.IsFineAt γ ((G).lambda - (G).rhoU))
    (ν : Module.Dual ℂ (G).splitSpace)
    (hν : (I).IsDominant ν)
    (hselected :
      let L : ABPTV.BottomLayerInput (C) X :=
        originalContentBottomLayerInput n μ hμ
          (central_signedContent_ne_zero s hpos μ hlen hform) X δ hX hlow hweight
      ∃ f : (I).data.innerPrincipal γ ν ⟶ (L.selectedLevi h23).inducing,
        Function.Surjective (Representations.linearMap f)) :
    OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation n) X)
      ((I).data.ordinaryFrom
        (centralOriginalDiscreteCoefficient s hs hpos μ hμ hlen hform γ) ν) := by
  let L : ABPTV.BottomLayerInput (C) X :=
    originalContentBottomLayerInput n μ hμ
      (central_signedContent_ne_zero s hpos μ hlen hform) X δ hX hlow hweight
  have hα : L.lambdaA = ω (fun i ↦ (signedContent μ i : ℂ)) := rfl
  exact h43 h23 X L hα γ hγ ν hν hselected

end ClassicalFPP.SectionFour
