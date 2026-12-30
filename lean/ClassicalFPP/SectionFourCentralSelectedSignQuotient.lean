import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourZeroGradedSign
/-! The prescribed zero-content factor has exactly the sign lines
required in the central normal form. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 370000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n s j b : ℕ} (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (hc : signedContent mu ≠ 0)
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (delta : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction delta)
    (hweight : (originalNativeCompactWeightData n).IsHighestWeight delta
      (originalNativeCompactWeight n (fun i ↦ (mu i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

local notation "c" => signedContent mu
local notation "r" => (contentLevelIndexSet c 0).card
local notation "C" => originalContentBottomLayerCartan n mu hmu hc
local notation "L" => originalContentBottomLayerInput n mu hmu hc X delta hX hlow hweight
local notation "c₀" => c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr

include hlen hform in
/-- The actual selected residual representation, already used in
Proposition 4.3, is a Langlands quotient with exactly j sign coordinates
and b trivial coordinates. The residual representation is unchanged. -/
theorem centralSelectedZero_sign_quotient
    (S : OriginalContentSelectedZeroFactors n mu hmu hc (C) X (L) h23)
    (hSRV : (originalZeroFinePrincipalData r).Proposition41LanglandsStatement) :
    r = j + b ∧
      HasPrescribedSignQuotient j (zeroGradeObject (c₀) (zeroContentProductAxes_zero_grading c)
        S.W S.W_harishChandra) :=
  ⟨(central_normal_zero_fibre_counts mu hlen hform).2.2,
    zeroGradeObject_prescribed_sign hSRV (c₀) (zeroContentProductAxes_zero_grading c)
      S.W S.W_harishChandra S.W_irreducible
      (zeroContentFibreWeight mu) (zeroContentFibreWeight_antitone mu hmu)
      (zeroContentFibreWeight_compactParameter mu hmu)
      (central_normal_zero_fibre_canonical_line_weight mu hlen hform)
      (originalContentSelectedZero_prescribed_lowest n mu hmu hc (C) X (L) h23 rfl S)⟩

end ClassicalFPP.SectionFour
