import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneDiscreteSeriesUniversalIntertwiner
import ClassicalFPP.SectionFourPlaneDiscreteSeriesTransition

/-! Identification of an abstract irreducible plane module from its lowest
circle weight. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.style.haveILetI false

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

/-- Every irreducible Harish--Chandra module for the original orthogonal
plane with least absolute circle weight $k\geq2$ is isomorphic, as a
module for the complex derived Lie algebra, to the constructed two-string
module. -/
theorem exists_planeDiscreteLieEquiv_of_lowest_circle
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    [IsSimpleModule (jointActionAlgebra ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
    (k : ℕ) (hk : 2 ≤ k)
    (hlow : HasLowestPlaneCircleWeight (D := D) k) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    Nonempty (planeDiscreteCarrier ≃ₗ⁅ℂ, planeLie⁆ D) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  obtain ⟨vp, vm, hp, hm, hspan⟩ :=
    exists_planeOriginalPrimitiveGenerators ρ h k hk hlow
  have hHp : ⁅planeH, vp⁆ = (k : ℂ) • vp := by
    have hh := hp.lie_h
    change ⁅-planeH, vp⁆ = -(k : ℂ) • vp at hh
    rw [neg_lie, neg_smul] at hh
    exact neg_injective hh
  have hFp : ⁅planeF, vp⁆ = 0 := hp.lie_e
  exact ⟨planeAbstractLieEquiv k (by omega) vp vm hp.ne_zero hHp hFp
    hm.ne_zero hm.lie_h hm.lie_e hspan⟩

end ClassicalFPP.SectionFour.RealPlane
