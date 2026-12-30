import ClassicalFPP.OrdinaryDiscreteReciprocity
import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourCentralOrdinaryCompactCartan
import ClassicalFPP.SectionFourRelativeInductionReciprocity
import ClassicalFPP.SectionThreeRealization

/-! Direct identification of the actual central discrete coefficient
by a nonzero normalized parabolic coefficient functional. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "I" => centralOriginalInductionGeometry s hs hpos μ hμ hlen hform
local notation "τ" => centralOriginalHalfRootTau s hs hpos μ hμ hlen hform

/-- Frobenius reciprocity for the actual central discrete coefficient,
whose compact-Cartan degree has been proved to be zero. -/
def centralOriginalDiscreteCoefficientHomEquiv
    (γ : Representations (I).cartanPair) (Y : Representations (I).leviPair) :=
  (I).data.discreteCoefficientHomEquiv
    (centralOriginalCommonCartanRelativeData_degree_zero s hs hpos μ hμ hlen hform)
    (τ) γ Y

/-- To identify the prescribed actual discrete coefficient, it suffices
to construct a nonzero normalized parabolic functional on an irreducible
candidate. Both the Lie action and the entire compact coaction are preserved. -/
theorem centralOriginalDiscreteCoefficient_iso_of_parabolic_functional
    (h42 : (centralOriginalHalfRootData s hs hpos μ hμ hlen hform).Proposition42ForwardStatement)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hδ : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (γ : Representations (I).cartanPair)
    (hγ : OrdinaryInduction.IsFineAt γ
      ((centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).lambda -
        (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).rhoU))
    (Y : Representations (I).leviPair) (hY : Y.IsIrreducible)
    (f : (I).data.cartan.parabolicRestrictionFunctor.obj Y ⟶
      (I).data.cartan.normalizedInflationFunctor.obj (pairCharacterTwist (τ) γ))
    (hf : f ≠ 0) :
    Nonempty (Y ≅ centralOriginalDiscreteCoefficient s hs hpos μ hμ hlen hform γ) :=
  (I).data.discreteCoefficient_iso_of_functional
    (centralOriginalCommonCartanRelativeData_degree_zero s hs hpos μ hμ hlen hform)
    (τ) γ Y hY
    (centralOriginalDiscreteCoefficient_properties s hs hpos μ hμ hlen hform h42 δ hδ γ hγ).2.1
    f hf

end ClassicalFPP.SectionFour
