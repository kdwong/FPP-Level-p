import ClassicalFPP.SectionFourPlaneSignedFibre
import ClassicalFPP.SectionFourPlaneCircleIntegration

/-!
# The determinant twist on rotations and reflection

The determinant character of the orthogonal plane is trivial on its
special orthogonal subgroup and takes the value `-1` on the original
coordinate reflection. Thus a determinant twist leaves the circle action
unchanged and alters only the reflection parity. The character is smooth
and locally equal to one at the identity.
-/

noncomputable section
open Filter Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped ContDiff Manifold Matrix.Norms.Operator SpecialOrthogonalCayley Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O₂" => planeOriginalPlaneCompact
local notation "SO₂" => ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)

/-- The determinant sign is continuous on the actual orthogonal plane. -/
theorem planePlaneDetSign_continuous : Continuous planePlaneDetSign :=
  detSignCharacter_continuous.comp continuous_subtype_val

/-- The determinant sign is smooth on the actual orthogonal plane. -/
theorem planePlaneDetSign_smooth :
    ContMDiff Iₒ 𝓘(ℝ, ℂ) ∞ planePlaneDetSign :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom
    planePlaneDetSign planePlaneDetSign_continuous

/-- The determinant sign is locally equal to one at the identity. -/
theorem planePlaneDetSign_eventually_one :
    planePlaneDetSign =ᶠ[𝓝 (1 : O₂)] (fun _ => (1 : ℂˣ)) := by
  have hd : Continuous (fun g : O₂ => g.val.val.det) :=
    (contDiff_det (𝕜 := ℝ) (n := Fin 2)).continuous.comp
      (Units.continuous_val.comp continuous_subtype_val)
  have hp : ∀ᶠ g in 𝓝 (1 : O₂), 0 < g.val.val.det :=
    hd.continuousAt.eventually (eventually_gt_nhds (by simp))
  filter_upwards [hp] with g hg
  apply Units.ext
  rw [planePlaneDetSign, MonoidHom.comp_apply, detSignCharacter_apply]
  change (SignType.sign g.val.val.det : ℂ) = 1
  rw [sign_pos hg]
  simp

/-- The determinant sign is trivial on the actual plane rotation subgroup. -/
theorem planePlaneDetSign_circle (g : SO₂) :
    planePlaneDetSign (planeOriginalSpecialOrthogonalPlaneInclusion g) = 1 := by
  apply Units.ext
  rw [planePlaneDetSign, MonoidHom.comp_apply, detSignCharacter_apply]
  have hd : (planeOriginalSpecialOrthogonalPlaneInclusion g).val.val.det = 1 := by
    have hg := (typeASpecialOrthogonalToDeterminantKernel (J := Fin 2) g).property
    have he : (GeneralLinearGroup.det.comp (O₂).subtype)
        (typeASpecialOrthogonalToDeterminantKernel (J := Fin 2) g).val = 1 :=
      MonoidHom.mem_ker.mp hg
    have he' := congrArg (fun u : ℝˣ => (u : ℝ)) he
    change (planeOriginalSpecialOrthogonalPlaneInclusion g).val.val.det = 1 at he'
    exact he'
  change (SignType.sign (planeOriginalSpecialOrthogonalPlaneInclusion g).val.val.det : ℂ) = 1
  simp [hd]

/-- The signed and unsigned plane fibres have the same rotation action. -/
theorem planeSignedFibreRepresentation_circle
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    (ρ : Representation ℂ O₂ D) (m : ℕ) (g : SO₂) :
    planeSignedFibreRepresentation ρ m
      (planeOriginalSpecialOrthogonalPlaneInclusion g) =
      ρ (planeOriginalSpecialOrthogonalPlaneInclusion g) := by
  simp [planeSignedFibreRepresentation, scalarCharacterTwist,
    planePlaneDetSign_circle]

/-- The original coordinate reflection has negative determinant sign. -/
theorem planePlaneDetSign_reflection :
    planePlaneDetSign planeOriginalPlaneReflection = -1 := by
  apply Units.ext
  rw [planePlaneDetSign, MonoidHom.comp_apply, detSignCharacter_apply]
  change (SignType.sign planeOriginalPlaneReflection.val.val.det : ℂ) = -1
  rw [planeOriginalPlaneReflection_val]
  norm_num [Matrix.det_fin_two]

/-- The determinant sign has order at most two. -/
theorem planePlaneDetSign_inv : planePlaneDetSign⁻¹ = planePlaneDetSign := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  change (planePlaneDetSign g : ℂ)⁻¹ = (planePlaneDetSign g : ℂ)
  rw [planePlaneDetSign, MonoidHom.comp_apply, detSignCharacter_apply]
  cases hs : SignType.sign g.val.val.det <;> simp [hs]

/-- Every integral power of the determinant sign is self-inverse. -/
theorem planePlaneDetSign_pow_inv (m : ℕ) :
    (planePlaneDetSign ^ m)⁻¹ = planePlaneDetSign ^ m := by
  ext g
  simp only [MonoidHom.inv_apply, MonoidHom.pow_apply, ← inv_pow]
  rw [← MonoidHom.inv_apply, planePlaneDetSign_inv]

/-- The scalar value of every integral sign power is smooth. -/
theorem planePlaneDetSign_pow_smooth_value (m : ℕ) :
    ContMDiff Iₒ 𝓘(ℝ, ℂ) ∞
      (fun g : O₂ => (((planePlaneDetSign ^ m) g : ℂˣ) : ℂ)) := by
  exact Units.contMDiff_val.comp (planePlaneDetSign_smooth.pow m)

/-- Every integral sign power is locally equal to one at the identity. -/
theorem planePlaneDetSign_pow_eventually_one (m : ℕ) :
    (planePlaneDetSign ^ m) =ᶠ[𝓝 (1 : O₂)] (fun _ => (1 : ℂˣ)) := by
  filter_upwards [planePlaneDetSign_eventually_one] with g hg
  simp [hg]

end ClassicalFPP.SectionFour.RealPlane
