import ClassicalFPP.SectionFiveQuaternionicOrdinarySymmetricScalar
import ClassicalFPP.SymmetricHomogeneousTraceNormalization

/-! The normalized symmetric coefficient on the entire actual ordinary Levi algebra. -/

noncomputable section
open ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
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
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
local notation "tr" X => quaternionicResidualRegularFibreTrace s m i X
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
private local instance : FiniteDimensional ℂ (U).V :=
  quaternionicResidualOrdinaryFibreDefiningModule_finite s m d (d i)

/-- Removing half the line trace gives a traceless defining operator,
for every element of the actual ordinary Levi algebra. -/
theorem quaternionicResidualOrdinaryFibre_tracefree (X : L) :
    LinearMap.trace ℂ (U).V
      ((U).action X - ((tr X) / 2) • (LinearMap.id : Module.End ℂ (U).V)) = 0 := by
  exact Representations.actionTrace_sub_half U (quaternionicResidualRegularFibre_finrank s m i) X

/-- For every Levi element, the normalized line action is the symmetric
action of its traceless defining operator plus $x$ times its line trace.
Thus the compensating degree removes the scalar part on the entire Levi,
not only on the chosen regular split element. -/
theorem quaternionicResidualOrdinaryNormalizedSymmetricLine_action
    (k : ℕ) (x : ℝ) (X : L)
    (v : (Representations.symmetricHomogeneous U k).V) :
    let a : SymmetricAlgebra ℂ (U).V := v.val
    ((quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).action X v).val =
      SymmetricAlgebraDerivation.extension
        ((U).action X - ((tr X) / 2) • (LinearMap.id : Module.End ℂ (U).V)) a +
          ((x : ℂ) * tr X) • a := by
  intro a
  have hχ : (quaternionicResidualOrdinaryLineParameter s m i (x - (k : ℝ) / 2)).differential X =
      ((x : ℂ) - (k : ℂ) / 2) * tr X := by
    rw [quaternionicResidualOrdinaryLineParameter_differential]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  exact Representations.symmetricHomogeneous_twist_action_trace_compensation U k
    (quaternionicResidualOrdinaryLineParameter s m i (x - (k : ℝ) / 2)) X (tr X) (x : ℂ) hχ v

end ClassicalFPP.SectionFive
