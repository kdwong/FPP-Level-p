import ClassicalFPP.SectionFourCentralLowestCommonTangent
import ClassicalFPP.SectionFourCentralOrdinaryNestedInclusions

/-! Restriction of the actual selected original Levi module to the full
common Cartan and full common compact stabilizer. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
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
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "M" => centralOriginalCommonContentLeviAmbientPair
  s hs hpos μ hμ hlen hform
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The common Cartan inclusion into the original content Levi agrees
with the actual inclusion of the common compact tangent. -/
theorem centralOriginalCommonCartanToContentLevi_inclusion :
    (LieSubalgebra.inclusion (G).cartan_le_levi).comp (C).inclusion =
      (M).inclusion := by
  apply LieHom.ext
  intro D
  apply Subtype.ext
  have hc := DFunLike.congr_fun
    (centralOriginalCommonCartanPair_inclusion s hs μ hlen hform) D
  have hm := DFunLike.congr_fun
    (centralOriginalCommonContentLeviAmbientPair_inclusion
      s hs hpos μ hμ hlen hform) D
  change (((C).inclusion D : (G).cartan) :
    ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
      (centralOriginalCommonAmbientPair s hs μ).inclusion D at hc
  change (((M).inclusion D : (R).l) :
    ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
      (centralOriginalCommonAmbientPair s hs μ).inclusion D at hm
  exact hc.trans hm.symm

/-- Restrict any original content Levi representation first to the full
common compact stabilizer and then to its common Cartan Lie algebra. -/
def centralOriginalContentLeviModule_commonCartan
    (Z : Representations (R).leviPair) : Representations (C) :=
  Representations.inflate
    (LieSubalgebra.inclusion (G).cartan_le_levi)
    (centralOriginalCommonCartanToContentLevi_inclusion
      s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartanToContentLevi_adjoint
      s hs hpos μ hμ hlen hform)
    (Representations.restrictCompact
      (centralOriginalCommonContentLeviCompactRestriction
        s hs hpos μ hμ hlen hform) Z)

end ClassicalFPP.SectionFour
