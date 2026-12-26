import ClassicalFPP.SectionFiveQuaternionicLineDifferential
import ClassicalFPP.SymmetricHomogeneousLieCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerAdjointFixed

/-! The actual orbit differential of the native raw quaternionic symmetric powers. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Quaternion Manifold ContDiff TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private def quaternionicDefiningOrbitCoordinates (z : ℂ × ℂ) : ℍ →L[ℝ] ℂ × ℂ :=
  ((quaternionComplexCoordinates.restrictScalars ℝ).toLinearMap.comp
    (LinearMap.mulRight ℝ (quaternionComplexCoordinates.symm z))).toContinuousLinearMap

/-- The literal unnormalized quaternionic defining representation is smooth. -/
theorem quaternionicLineComplexLeft_smooth :
    IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ℍ)) inferInstance quaternionicLineComplexLeft := by
  apply (isSmoothFiniteRepresentation_iff_contMDiff inferInstance
    quaternionicLineComplexLeft (LinearEquiv.refl ℂ (ℂ × ℂ))).mpr
  intro z
  change ContMDiff 𝓘(ℝ, ℍ) 𝓘(ℝ, ℂ × ℂ) ∞
    (quaternionicDefiningOrbitCoordinates z ∘ (Units.val : ℍˣ → ℍ))
  exact (quaternionicDefiningOrbitCoordinates z).contMDiff.comp Units.contMDiff_val

/-- On every actual quaternionic tangent, the orbit differential is
left multiplication in the prescribed complex defining coordinates. -/
theorem quaternionicLineComplexLeft_differential
    (Y : GroupLieAlgebra 𝓘(ℝ, ℍ) ℍˣ) (z : ℂ × ℂ) :
    finiteRepresentationDifferential inferInstance quaternionicLineComplexLeft
      quaternionicLineComplexLeft_smooth Y z =
        quaternionComplexCoordinates
          (LieGroups.unitsLieAlgebraEquiv Y * quaternionComplexCoordinates.symm z) := by
  rw [finiteRepresentationDifferential_apply]
  have he := finiteOrbitDerivative_map inferInstance quaternionicLineComplexLeft
    (LinearEquiv.refl ℂ (ℂ × ℂ)) quaternionicLineComplexLeft_smooth z Y
  change finiteOrbitDerivative inferInstance quaternionicLineComplexLeft z Y =
    mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℂ × ℂ)
      (quaternionicDefiningOrbitCoordinates z ∘ (Units.val : ℍˣ → ℍ)) 1 Y at he
  rw [he, mfderiv_comp_apply (1 : ℍˣ)
    (quaternionicDefiningOrbitCoordinates z).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    ((Units.contMDiff_val (n := ∞)).mdifferentiableAt (by simp)),
    (quaternionicDefiningOrbitCoordinates z).hasFDerivAt.hasMFDerivAt.mfderiv,
    ← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val]
  rfl

/-- The unnormalized symmetric power of the original defining action. -/
def quaternionicLineRawSymmetricPower (k : ℕ) :
    Representation ℂ ℍˣ (Sym[ℂ]^k (ℂ × ℂ)) :=
  (exists_symmetricPower_representation quaternionicLineComplexLeft k).choose

private theorem quaternionicLineRawSymmetricPower_tprod
    (k : ℕ) (q : ℍˣ) (v : Fin k → ℂ × ℂ) :
    quaternionicLineRawSymmetricPower k q (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (quaternionicLineComplexLeft q ∘ v) :=
  (exists_symmetricPower_representation quaternionicLineComplexLeft k).choose_spec q v

/-- The native raw symmetric power is exactly the previously prescribed
symmetric linear map on the entire coefficient space. -/
theorem quaternionicLineRawSymmetricPower_eq (k : ℕ) (q : ℍˣ) :
    quaternionicLineRawSymmetricPower k q =
      symmetricPowerLinearMap (quaternionicLineComplexLeft q) k := by
  apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) (ℂ × ℂ))
  intro v
  rw [quaternionicLineRawSymmetricPower_tprod, symmetricPowerLinearMap_tprod]

/-- Every native raw symmetric coefficient is finite dimensional and smooth. -/
theorem quaternionicLineRawSymmetricPower_smooth (k : ℕ) :
    ∃ h : Module.Finite ℂ (Sym[ℂ]^k (ℂ × ℂ)),
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ℍ)) h (quaternionicLineRawSymmetricPower k) :=
  isSmoothFiniteRepresentation_symmetricPower quaternionicLineComplexLeft k inferInstance
    quaternionicLineComplexLeft_smooth (quaternionicLineRawSymmetricPower k)
    (quaternionicLineRawSymmetricPower_tprod k)

/-- The actual differential on the whole native symmetric power is the
factor-sum derivation of the actual defining differential, including degree zero. -/
theorem quaternionicLineRawSymmetricPower_differential (k : ℕ)
    (h : Module.Finite ℂ (Sym[ℂ]^k (ℂ × ℂ)))
    (hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ℍ)) h (quaternionicLineRawSymmetricPower k))
    (Y : GroupLieAlgebra 𝓘(ℝ, ℍ) ℍˣ) (z : Sym[ℂ]^k (ℂ × ℂ)) :
    finiteRepresentationDifferential h (quaternionicLineRawSymmetricPower k) hs Y z =
      symmetricPowerDerivation (finiteRepresentationDifferential inferInstance
        quaternionicLineComplexLeft quaternionicLineComplexLeft_smooth Y) k z := by
  have he : finiteRepresentationDifferential h (quaternionicLineRawSymmetricPower k) hs Y =
      symmetricPowerDerivation (finiteRepresentationDifferential inferInstance
        quaternionicLineComplexLeft quaternionicLineComplexLeft_smooth Y) k := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) (ℂ × ℂ))
    intro v
    rw [finiteRepresentationDifferential_symmetricPower quaternionicLineComplexLeft inferInstance
      quaternionicLineComplexLeft_smooth k (quaternionicLineRawSymmetricPower k)
      (quaternionicLineRawSymmetricPower_tprod k) h hs, symmetricPowerDerivation_tprod]
  exact LinearMap.congr_fun he z

end ClassicalFPP.SectionFive
