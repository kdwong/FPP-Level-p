import ClassicalFPP.SectionFiveQuaternionicOrdinarySymmetricCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinarySymmetricScalar

/-! Full compact point actions in the actual quaternionic symmetric coordinates. -/

noncomputable section
open ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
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

variable (s m : ℕ) (i : Fin s) (k : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
local notation "Z" => quaternionicResidualOrdinarySymmetricLine s m i k
local notation "E" => quaternionicResidualRegularFibreCoordinates s m i
local notation "C" => quaternionicResidualOrdinarySymmetricLineCoordinates s m i k

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
private local instance : FiniteDimensional ℂ (U).V :=
  quaternionicResidualOrdinaryFibreDefiningModule_finite s m d (d i)

/-- In the prescribed coordinates, every compact inducing point acts
by the literal symmetric power of its actual defining line action. -/
theorem quaternionicResidualOrdinarySymmetricLineCoordinates_atPoint
    (p : B →ₐ[ℂ] ℂ) (v : (Z).V) :
    (C) (atPoint p (Z).coaction v) =
      symmetricPowerLinearMap ((E).conj (atPoint p (U).coaction)) k ((C) v) :=
  Representations.symmetricHomogeneousCoordinatesEquiv_atPoint (P := M) U E k p v

/-- The compensating continuous parameter disappears at every point
of the full actual compact inducing group. -/
theorem quaternionicResidualOrdinaryNormalizedSymmetricLine_atPoint
    (x : ℝ) (p : B →ₐ[ℂ] ℂ) (v : (Z).V) :
    atPoint p (quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).coaction v =
      atPoint p (Z).coaction v := by
  let χ := quaternionicResidualOrdinaryLineParameter s m i (x - (k : ℝ) / 2)
  change atPoint p (pairCharacterTwist χ Z).coaction v = _
  have hχ : (χ.value : B) = 1 := rfl
  have hc : p (χ.value : B) = 1 := (congrArg p hχ).trans (map_one p)
  exact (pairCharacterTwist_atPoint (P := M) χ Z p v).trans
    ((congrArg (fun c : ℂ ↦ c • atPoint p (Z).coaction v) hc).trans (one_smul ℂ _))

/-- The actual normalized line coefficient has the same symmetric
compact action for every real continuous exponent. -/
theorem quaternionicResidualOrdinaryNormalizedSymmetricLineCoordinates_atPoint
    (x : ℝ) (p : B →ₐ[ℂ] ℂ) (v : (Z).V) :
    (C) (atPoint p (quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).coaction v) =
      symmetricPowerLinearMap ((E).conj (atPoint p (U).coaction)) k ((C) v) := by
  exact (congrArg C
    (quaternionicResidualOrdinaryNormalizedSymmetricLine_atPoint s m i k x p v)).trans
      (quaternionicResidualOrdinarySymmetricLineCoordinates_atPoint s m i k p v)

end ClassicalFPP.SectionFive
