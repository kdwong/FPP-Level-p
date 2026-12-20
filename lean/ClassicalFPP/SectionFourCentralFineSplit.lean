import ClassicalFPP.SectionFourCentralHalfRootTau
import ClassicalFPP.OrdinaryInductionFineSplit

/-! The fine differential on the actual central split Cartan. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false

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

/-- The prescribed fine differential vanishes on each split direction of
the actual common Cartan. -/
theorem centralOriginalFineParameter_split_zero
    (h42 : (K).Proposition42ForwardStatement) (H : (G).splitSpace) :
    ((G).lambda - (G).rhoU) H.val = 0 :=
  OrdinaryInduction.SRV.fine_parameter_split_zero (I) (K) h42 H

end ClassicalFPP.SectionFour
