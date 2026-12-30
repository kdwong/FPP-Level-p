import ClassicalFPP.SectionFourCentralHalfRootTau
import ClassicalFPP.SectionFourOriginalBottomInput

/-! The actual central discrete coefficient supplied by SR--V Proposition 4.2. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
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
local notation "D" => originalNativeCompactWeightData n
local notation "ω" => originalNativeCompactWeight n

/-- Actual compact-Cartan cohomological induction of the fine character
twisted by the determinant of the selected root spaces. -/
abbrev centralOriginalDiscreteCoefficient
    (γ : Representations (I).cartanPair) : Representations (I).leviPair :=
  (I).data.discreteCoefficient
    (centralOriginalHalfRootTau s hs hpos μ hμ hlen hform) γ

/-- The authorized forward assertion of SR--V 4.2 applies to the actual
central coefficient, for every fine character of the prescribed weight. -/
theorem centralOriginalDiscreteCoefficient_properties
    (h42 : (K).Proposition42ForwardStatement)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hδ : (D).IsHighestWeight δ (ω (fun i ↦ (μ i : ℂ))))
    (γ : Representations (I).cartanPair)
    (hγ : OrdinaryInduction.IsFineAt γ ((G).lambda - (G).rhoU)) :
    (centralOriginalDiscreteCoefficient s hs hpos μ hμ hlen hform γ).IsHarishChandra ∧
      (centralOriginalDiscreteCoefficient s hs hpos μ hμ hlen hform γ).IsIrreducible ∧
        ∀ (H : (G).splitSpace)
          (v : (centralOriginalDiscreteCoefficient s hs hpos μ hμ hlen hform γ).V),
          (centralOriginalDiscreteCoefficient s hs hpos μ hμ hlen hform γ).action
            (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H.val) v = 0 := by
  have hc := central_signedContent_ne_zero s hpos μ hlen hform
  have hμ₀ := originalContentBottomCartan_isLambdaA n μ hμ hc
  exact h42.2 δ (ω (fun i ↦ (μ i : ℂ))) hδ hμ₀ γ hγ

end ClassicalFPP.SectionFour
