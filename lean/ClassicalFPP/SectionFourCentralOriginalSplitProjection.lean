import ClassicalFPP.SectionFourCentralOriginalCartanGeometry
import ClassicalFPP.OrdinarySplitProjection

/-! The Killing-orthogonal split projection for the original central datum. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private abbrev centralG {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :=
  centralOriginalCartanGeometry s hs hpos mu hmu hlen hform

/-- The actual split projection is characterized by the Killing form
and the Cartan involution. It is determined before the continuous
inducing character is chosen. -/
def centralOriginalSplitProjection {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) →ₗ[ℂ]
      (centralG s hs hpos mu hmu hlen hform).splitSpace :=
  Classical.choose ((centralG s hs hpos mu hmu hlen hform).exists_splitProjection)

theorem centralOriginalSplitProjection_cartan {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (H : (centralG s hs hpos mu hmu hlen hform).cartan) :
    ((centralOriginalSplitProjection s hs hpos mu hmu hlen hform H.val :
        (centralG s hs hpos mu hmu hlen hform).splitSpace) :
      (centralG s hs hpos mu hmu hlen hform).cartan) =
        (1 / 2 : ℂ) •
          (H - (centralG s hs hpos mu hmu hlen hform).thetaCartan H) :=
  (Classical.choose_spec
    ((centralG s hs hpos mu hmu hlen hform).exists_splitProjection)).1 H

theorem centralOriginalSplitProjection_orthogonal {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
    (Y : (centralG s hs hpos mu hmu hlen hform).splitSpace) :
    killingForm ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) X
      ((centralG s hs hpos mu hmu hlen hform).splitInclusion Y) =
    killingForm ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
      ((centralG s hs hpos mu hmu hlen hform).splitInclusion
        (centralOriginalSplitProjection s hs hpos mu hmu hlen hform X))
      ((centralG s hs hpos mu hmu hlen hform).splitInclusion Y) :=
  (Classical.choose_spec
    ((centralG s hs hpos mu hmu hlen hform).exists_splitProjection)).2 X Y

/-- The actual split projection is onto; hence every continuous
inducing differential is detected by the prescribed common Cartan. -/
theorem centralOriginalSplitProjection_surjective {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    Function.Surjective (centralOriginalSplitProjection s hs hpos mu hmu hlen hform) :=
  (centralG s hs hpos mu hmu hlen hform).splitProjection_surjective
    (centralOriginalSplitProjection s hs hpos mu hmu hlen hform)
    (centralOriginalSplitProjection_cartan s hs hpos mu hmu hlen hform)

end ClassicalFPP.SectionFour
