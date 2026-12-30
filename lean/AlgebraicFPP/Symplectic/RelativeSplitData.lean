import ClassicalFPP.SplitDiscreteSeries
import ClassicalFPP.ExternalOrdinaryInduction

/-! Relative induction at the zero parameter in a split Levi. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

variable {C h : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing h] [LieAlgebra ℂ h]
  {Q : GKCoordinates C h} [Q.Presentation]

/-- The inner parabolic is the intersection with the coarse Levi.
The projection to the discrete datum is the block projection followed
by the given projection of the fine Levi, which may omit its split centre.
The compact map is checked on the full ambient coordinate algebra. -/
structure RelativeSplitInduction (d c : Fin n → ℝ)
    (M : NormalizedData (L c) Q)
    (χ : PairCharacter M.parabolicData.parabolicPair)
    (Z : Representations.{0} Q) : Prop where
  refines : ∀ i j, w c i < w c j → w d i < w d j
  parabolic : M.parabolicData.parabolic = (p d).comap (l c).incl
  discrete : ∃ j : l d →ₗ⁅ℂ⁆ h,
    DiscreteSplitFibre d Q (M.parabolicData.compact.coordinate.comp (r c)) j Z ∧
    ∀ Y : M.parabolicData.parabolic, ∀ X : p d, Y.val.val = X.val →
      M.parabolicData.projection Y = j (lemma47OriginalSplitLeviProjection n d X)
  compact : (χ.value : C) = 1
  zero : ∀ Y, χ.differential Y = 0

end ClassicalFPP.SectionFour
