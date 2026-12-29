import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneDiscreteSeriesReflectedIdentification
import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactDifferential
import ClassicalFPP.SectionFourPlaneCircleIntegrationBoth

/-! Orthogonal-plane equivariance of the two-string identification. -/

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

private local instance groupIdentificationReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance groupIdentificationTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

/-- The canonical map from the two-string module intertwines the full
orthogonal-plane action when its primitive vectors are related by the
coordinate reflection. -/
theorem planeAbstractStringMap_group
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (k : ℕ) (hk : 0 < k) (vp : D)
    (hvpH : ⁅planeH, vp⁆ = (k : ℂ) • vp)
    (hvm0 : ρ planeOriginalPlaneReflection vp ≠ 0)
    (hvmH : ⁅planeH, ρ planeOriginalPlaneReflection vp⁆ =
      -(k : ℂ) • ρ planeOriginalPlaneReflection vp)
    (hvmE : ⁅planeE, ρ planeOriginalPlaneReflection vp⁆ = 0) :
    let vm := ρ planeOriginalPlaneReflection vp
    ∀ g v,
      planeAbstractStringMap vp vm
          (planeDiscreteCompactAction k hk g v) =
        ρ g (planeAbstractStringMap vp vm v) := by
  let vm := ρ planeOriginalPlaneReflection vp
  let φ := planeAbstractStringMap vp vm
  have hH (v : planeDiscreteCarrier) :
      φ (planeDiscreteH k v) = ⁅planeH, φ v⁆ := by
    have he := congrArg (fun T : planeDiscreteCarrier →ₗ[ℂ] D => T v)
      (planeAbstractStringMap_H k vp vm hvpH hvm0 hvmH hvmE)
    exact he
  have hZ (v : planeDiscreteCarrier) :
      φ (smoothLocallyFiniteDifferential
          (planeDiscreteCompactAction_smoothLocallyFinite k hk)
          planeOriginalCircleTangent v) =
        smoothLocallyFiniteDifferential h.isSmoothLocallyFinite
          planeOriginalCircleTangent (φ v) := by
    rw [planeDiscreteCompactDifferential_circleTangent,
      LinearMap.smul_apply, map_smul, hH]
    have ht := planeOriginalInducing_cartan ρ h (φ v)
    rw [ht]
    simp [smul_smul, Complex.I_mul_I]
  have hR (v : planeDiscreteCarrier) :
      φ (planeDiscreteCompactAction k hk planeOriginalPlaneReflection v) =
        ρ planeOriginalPlaneReflection (φ v) := by
    have he := congrArg (fun T : planeDiscreteCarrier →ₗ[ℂ] D => T v)
      (planeAbstractStringMap_reflection ρ h k hk vp)
    simpa only [LinearMap.comp_apply] using he
  exact planeOriginalCircleReflection_intertwines_bothLocallyFinite
    (planeDiscreteCompactAction k hk) ρ
    (planeDiscreteCompactAction_smoothLocallyFinite k hk)
    h.isSmoothLocallyFinite φ hZ hR

/-- Every irreducible original orthogonal-plane Harish--Chandra module whose
least absolute circle weight is at least two is equivalent to the
constructed two-string module, both for the derived plane Lie algebra and
for the full orthogonal-plane group. -/
theorem exists_planeDiscreteGroupLieEquiv_of_lowest_circle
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
    ∃ e : planeDiscreteCarrier ≃ₗ⁅ℂ, planeLie⁆ D,
      ∀ g v, e (planeDiscreteCompactAction k (by omega) g v) = ρ g (e v) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  obtain ⟨vp, hvp0, hvpH⟩ := hlow.1
  obtain ⟨hvpF, hvm0, hvmH, hvmE, hspan⟩ :=
    planeReflectedPrimitiveData ρ h k hk hlow vp hvp0 hvpH
  let vm := ρ planeOriginalPlaneReflection vp
  let e := planeAbstractLieEquiv k (by omega) vp vm hvp0 hvpH hvpF
    hvm0 hvmH hvmE hspan
  refine ⟨e, ?_⟩
  intro g v
  exact planeAbstractStringMap_group ρ h k (by omega) vp hvpH
    hvm0 hvmH hvmE g v

end ClassicalFPP.SectionFour.RealPlane
