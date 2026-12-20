import ClassicalFPP.SectionFourCentralHalfRootData

/-! The determinant character of the actual selected central root spaces. -/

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
local notation "C" => centralOriginalCommonCartanPair s hs μ hlen hform
local notation "I" => centralOriginalInductionGeometry s hs hpos μ hμ hlen hform
local notation "K" => centralOriginalHalfRootData s hs hpos μ hμ hlen hform

/-- The determinant of the actual selected root-space representation
of the full common compact stabilizer. -/
abbrev centralOriginalHalfRootTau : PairCharacter (C) := (K).tau

/-- The determinant character is trivial infinitesimally on the split
Cartan because the selected action is the compact part of the adjoint action. -/
theorem centralOriginalHalfRootTau_split_zero (H : (G).splitSpace) :
    (centralOriginalHalfRootTau s hs hpos μ hμ hlen hform).differential H.val = 0 :=
  (K).tau_split_zero H

/-- The authorized forward assertion of SR--V 4.2, specialized to the
literal selected root-space determinant, gives the required differential. -/
theorem centralOriginalHalfRootTau_differential
    (h42 : (K).Proposition42ForwardStatement) (H : (G).cartan) :
    (centralOriginalHalfRootTau s hs hpos μ hμ hlen hform).differential H =
      (G).rhoU H - (I).rhoM H :=
  h42.1 H

end ClassicalFPP.SectionFour
