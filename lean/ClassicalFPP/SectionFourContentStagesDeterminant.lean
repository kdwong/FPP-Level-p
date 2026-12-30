import AlgebraicFPP.Symplectic.RadicalSumCompact
import ClassicalFPP.SectionFourContentStagesAmbient
import ClassicalFPP.SectionFourContentStagesRadicalSplit
import ClassicalFPP.SectionFourRationalSumDeterminant
import ClassicalFPP.NoncompactRadicalCoaction
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The actual compact normalization determinant for nested content parabolics. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "N" => contentTransformNestedData n μ hμ hc F hmono hodd hs
local notation "R" => (N).relative
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "B₂" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (F ∘ c)
local notation "φ" => contentCompactComplexStagesRestriction n c (F ∘ c) (fun i j hij ↦ congrArg F hij)

open private contentStages_fullAdjoint from ClassicalFPP.SectionFourContentStagesAmbient

/-- The fine compact action on the outer nilradical is its restriction
along the compact inclusion. -/
abbrev contentStagesRadicalSplit_inl_rational :=
  (N).outer_radical_colinear (contentStages_fullAdjoint n c (F ∘ c)
    (fun i j hij ↦ congrArg F hij))

/-- The relative nilradical is a subcomodule of the fine nilradical. -/
abbrev contentStagesRadicalSplit_inr_rational :=
  (N).relative_radical_colinear (contentStagesAmbient_adjoint n c (F ∘ c)
    (fun i j hij ↦ congrArg F hij))

/-- The compact determinant of the fine nilradical is the product
of the restricted outer determinant and the relative determinant. -/
theorem contentStages_determinant_coefficient :
    (Q₁).determinantCharacter =
      (φ) (Q₂).determinantCharacter * ((R).determinant.value : B) :=
  (N).determinantCharacter_stages (N).radical_inclusion (N).radical_decomposition
    (compactLeviComplexAlgebraicPointsSeparate n c)

end ClassicalFPP.SectionFour
