import ClassicalFPP.SectionFourPlaneDiscreteSeriesGroupIdentification

/-! Transport of the normalized plane-and-line inducing action through the
two-string identification. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.style.haveILetI false

/-- Naturality of the scalar half-trace normalization. -/
private theorem normalizedInducingAction_natural
    {p n V W : Type*} [LieRing p] [LieAlgebra ℂ p]
    [AddCommGroup n] [Module ℂ n] [FiniteDimensional ℂ n]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W)
    (πV : p →ₗ⁅ℂ⁆ Module.End ℂ V)
    (πW : p →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hf : ∀ X v, f (πV X v) = πW X (f v))
    (adN : p →ₗ⁅ℂ⁆ Module.End ℂ n)
    (ν : p →ₗ[ℂ] ℂ)
    (hν : ∀ X Y : p, ν ⁅X, Y⁆ = 0)
    (X : p) (v : V) :
    f (normalizedInducingAction πV adN ν hν X v) =
      normalizedInducingAction πW adN ν hν X (f v) := by
  change f (πV X v + (ν X + parabolicHalfTrace adN X) • v) =
    πW X (f v) + (ν X + parabolicHalfTrace adN X) • f v
  rw [map_add, map_smul, hf]

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]

/-- A homomorphism of derived plane Lie modules also intertwines the
untwisted action of every complex plane matrix, because the central
matrix direction acts trivially on both modules. -/
theorem planeAbstractLieHom_untwisted
    (k : ℕ) (vp vm : D)
    (hvpH : ⁅planeH, vp⁆ = (k : ℂ) • vp)
    (hvpF : ⁅planeF, vp⁆ = 0)
    (hvm0 : vm ≠ 0)
    (hvmH : ⁅planeH, vm⁆ = -(k : ℂ) • vm)
    (hvmE : ⁅planeE, vm⁆ = 0)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (v : planeDiscreteCarrier) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    let f := planeAbstractLieHom k vp vm hvpH hvpF hvm0 hvmH hvmE
    f (planeUntwistedAction X v) = planeUntwistedAction X (f v) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  exact (planeAbstractLieHom k vp vm hvpH hvpF hvm0 hvmH hvmE).map_lie
    (planeTracelessProjection X) v

/-- The identification intertwines the normalized action of the original
plane-and-line parabolic for every determinant and line exponent. -/
theorem planeAbstractLieHom_normalizedInducing
    (k : ℕ) (vp vm : D)
    (hvpH : ⁅planeH, vp⁆ = (k : ℂ) • vp)
    (hvpF : ⁅planeF, vp⁆ = 0)
    (hvm0 : vm ≠ 0)
    (hvmH : ⁅planeH, vm⁆ = -(k : ℂ) • vm)
    (hvmE : ⁅planeE, vm⁆ = 0)
    (x t : ℂ) (Y : planeParabolic) (v : planeDiscreteCarrier) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    let f := planeAbstractLieHom k vp vm hvpH hvpF hvm0 hvmH hvmE
    f (normalizedPlaneInducingAction
        (planeUntwistedAction (D := planeDiscreteCarrier)) x t Y v) =
      normalizedPlaneInducingAction
        (planeUntwistedAction (D := D)) x t Y (f v) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  exact normalizedInducingAction_natural
    (planeAbstractLieHom k vp vm hvpH hvpF hvm0 hvmH hvmE).toLinearMap
    ((planeUntwistedAction (D := planeDiscreteCarrier)).comp planeBlock)
    ((planeUntwistedAction (D := D)).comp planeBlock)
    (fun Z w => planeAbstractLieHom_untwisted k vp vm hvpH hvpF hvm0 hvmH hvmE
      (planeBlock Z) w)
    planeNilradicalAdjoint (t • planeDeterminantCharacter + x • planeLine)
    (by intro X Y; simp [planeDeterminantCharacter_lie, planeLine_lie]) Y v

/-- The same identification intertwines the normalized action of the
opposite plane-and-line parabolic. -/
theorem planeAbstractLieHom_normalizedOppositeInducing
    (k : ℕ) (vp vm : D)
    (hvpH : ⁅planeH, vp⁆ = (k : ℂ) • vp)
    (hvpF : ⁅planeF, vp⁆ = 0)
    (hvm0 : vm ≠ 0)
    (hvmH : ⁅planeH, vm⁆ = -(k : ℂ) • vm)
    (hvmE : ⁅planeE, vm⁆ = 0)
    (x t : ℂ) (Y : oppositePlaneParabolic) (v : planeDiscreteCarrier) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    let f := planeAbstractLieHom k vp vm hvpH hvpF hvm0 hvmH hvmE
    f (normalizedOppositePlaneInducingAction
        (planeUntwistedAction (D := planeDiscreteCarrier)) x t Y v) =
      normalizedOppositePlaneInducingAction
        (planeUntwistedAction (D := D)) x t Y (f v) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  exact normalizedInducingAction_natural
    (planeAbstractLieHom k vp vm hvpH hvpF hvm0 hvmH hvmE).toLinearMap
    ((planeUntwistedAction (D := planeDiscreteCarrier)).comp oppositePlaneBlock)
    ((planeUntwistedAction (D := D)).comp oppositePlaneBlock)
    (fun Z w => planeAbstractLieHom_untwisted k vp vm hvpH hvpF hvm0 hvmH hvmE
      (oppositePlaneBlock Z) w)
    oppositePlaneNilradicalAdjoint
    (t • oppositePlaneDeterminantCharacter + x • oppositePlaneLine)
    (by intro X Y; simp [oppositePlaneDeterminantCharacter_lie, oppositePlaneLine_lie])
    Y v

end ClassicalFPP.SectionFour.RealPlane
