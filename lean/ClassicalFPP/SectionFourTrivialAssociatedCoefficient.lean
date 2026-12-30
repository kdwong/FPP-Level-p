import AlgebraicFPP.Symplectic.CommonLeviCoefficient
import ClassicalFPP.SectionFourTrivialFineWallCompactInclusion
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourLemma47StandardModule

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}

local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "B" a => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation "r" => lemma47SplitCompactComplexRestriction
local notation "L" => lemma47SplitLeviPair
local notation "l" => lemma47OriginalSplitLeviLie n
local notation "K" => (originalSymplecticCartanPair n).pairCoordinates

/-- The canonical Lie map between the Levis of two associated flags. -/
def samePartitionLeviHom (source target : Fin n → ℝ)
    (h : ∀ i j : Ax, w target i = w target j ↔ w source i = w source j) :
    (l target) →ₗ⁅ℂ⁆ (l source) :=
  LieSubalgebra.inclusion (le_of_eq (lemma47SplitLeviLie_eq_of_same_partition target source h))

/-- The inducing coefficient on an associated fine flag is the same
module for the common Levi. Its Lie action and its rational compact
coaction are carried along the original inclusions. -/
abbrev exists_lemma47AssociatedInducingCoefficient
    (x y : Fin n → ℝ)
    (hpart : ∀ i j : Fin n ⊕ Fin n, w y i = w y j ↔ w x i = w x j)
    (hBx : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x))
    (Z : Representations.{0} (lemma47SplitLeviPair x)) :=
  common_levi_coefficient (K) (x := l x) (y := l y) (L x) (L y) (r x) (r y)
    (samePartitionLeviHom x y hpart) (fun _ ↦ rfl)
    (lemma47SplitLeviPair_inclusion x) (lemma47SplitLeviPair_inclusion y)
    (lemma47SplitLeviPair_adjoint x) (lemma47SplitLeviPair_adjoint y)
    (exists_lemma47SplitCompactEquiv_of_same_partition x y (fun i j ↦ (hpart i j).symm))
    hBx Z

end ClassicalFPP.SectionFour
