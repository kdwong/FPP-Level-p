import ClassicalFPP.SectionFiveQuaternionicOrdinarySymmetricCoefficient
import ClassicalFPP.SymmetricHomogeneousScalar
import ClassicalFPP.CentralActionEigenspaceAction

/-! The actual split scalar action and its continuous normalization. -/

noncomputable section
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (i : Fin s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "H" => quaternionicResidualOrdinaryLeviSplitElement s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d
private local instance : FiniteDimensional ℂ (U).V :=
  quaternionicResidualOrdinaryFibreDefiningModule_finite s m d (d i)

/-- The chosen split element has its defining eigenvalue on the actual
two-dimensional inducing line. -/
theorem quaternionicResidualOrdinaryFibre_split_action (v : (U).V) :
    (U).action H v = (d i : ℂ) • v := by
  unfold quaternionicResidualOrdinaryFibreDefiningModule at v ⊢
  exact Representations.centralActionEigenspace_self_action (P := M)
    (quaternionicResidualOrdinaryLeviDefiningModule s m d) H
    (quaternionicResidualOrdinaryLeviSplitElement_central s m d)
    (quaternionicResidualOrdinaryLeviSplitElement_fixed s m d) (d i : ℂ) v

/-- The actual line coefficient with its compensating continuous trace
character. -/
def quaternionicResidualOrdinaryNormalizedSymmetricLine (k : ℕ) (x : ℝ) : Representations M :=
  pairCharacterTwist (quaternionicResidualOrdinaryLineParameter s m i (x - (k : ℝ) / 2))
    (quaternionicResidualOrdinarySymmetricLine s m i k)

instance quaternionicResidualOrdinaryNormalizedSymmetricLine_finite (k : ℕ) (x : ℝ) :
    FiniteDimensional ℂ (quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).V :=
  quaternionicResidualOrdinarySymmetricLine_finite s m i k

/-- On the original chosen split element, the compensated line has
scalar exponent $2x$, with no contribution from the symmetric degree. -/
theorem quaternionicResidualOrdinaryNormalizedSymmetricLine_split_action
    (k : ℕ) (x : ℝ)
    (v : (quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).V) :
    (quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).action H v =
      (2 * (x : ℂ) * (d i : ℂ)) • v := by
  apply Representations.symmetricHomogeneous_twist_action_scalar U
    (quaternionicResidualRegularFibre_finrank s m i) k
    (quaternionicResidualOrdinaryLineParameter s m i (x - (k : ℝ) / 2))
    H (d i : ℂ) (x : ℂ) (quaternionicResidualOrdinaryFibre_split_action s m i)
  rw [quaternionicResidualOrdinaryLineParameter_differential]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  rfl

end ClassicalFPP.SectionFive
