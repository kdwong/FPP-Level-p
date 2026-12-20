import ClassicalFPP.SectionFourPlaneDiscreteSeriesActualFiniteGeneration

/-! Identification of the constructed plane action with the untwisted action
used in the original plane transition. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The original untwisted action of the complex plane matrices coincides
with the constructed action of the actual complexified plane Lie algebra. -/
theorem planeDiscreteActualLieAction_eq_untwisted (k : ℕ) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    (planeUntwistedAction (D := planeDiscreteCarrier)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom =
      planeDiscreteActualLieAction k := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  apply LieHom.ext
  intro Z
  rfl

/-- The constructed module satisfies the Harish--Chandra hypotheses in the
untwisted matrix realization used for the plane transition. -/
theorem planeDiscreteUntwistedHarishChandra (k : ℕ) (hk : 0 < k) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    IsHarishChandraModule
      (IG := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (IK := 𝓘(ℝ, planeOriginalPlaneCompactModel))
      planeOriginalPlaneCompact.subtype
      (planeDiscreteCompactAction k hk)
      ((planeUntwistedAction (D := planeDiscreteCarrier)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  rw [planeDiscreteActualLieAction_eq_untwisted k]
  exact planeDiscreteActualHarishChandra k hk

end ClassicalFPP.SectionFour.RealPlane
