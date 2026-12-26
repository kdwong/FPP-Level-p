import ClassicalFPP.SpinResidualVolume
import ClassicalFPP.SpinVolumeScalar

noncomputable section

open Representation Module Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]
  {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)

/-- The residual volume is the normalized action of an actual residual Spin word. -/
theorem residualVolume_eq_spinOperator (ho : Odd (Fintype.card I)) (i₀ : I) :
    ∃ g : spinGroup (residualForm i₀), residualVolume F i₀ =
      Complex.I ^ cliffordMonomialSquareExponent (({i₀} : Finset I)ᶜ).card •
        fullRepresentation F (residualInclusion i₀ g) := by
  let s : Finset I := ({i₀} : Finset I)ᶜ
  have hs : Even s.card := by
    obtain ⟨r, hr⟩ := ho
    refine ⟨r, ?_⟩
    have hc : s.card = Fintype.card I - 1 := by simp [s, Finset.card_compl]
    omega
  obtain ⟨g, hg⟩ := exists_residual_basisWord i₀ ⟨s, hs⟩ (by simp [s])
  let A := F.comp (CliffordAlgebra.even (form I)).val
  have he : A (complexCliffordOrderedEvenBasis (form I) (Pi.basisFun ℂ I) form_ortho ⟨s, hs⟩) =
      fullRepresentation F (residualInclusion i₀ g) := congrArg A hg.symm
  refine ⟨g, ?_⟩
  rw [residualVolume, coordinateSubsetVolume, map_smul]
  congr 1
  change F (complexCliffordOrderedEvenBasis (form I) (Pi.basisFun ℂ I) form_ortho ⟨s, hs⟩).val =
    fullRepresentation F (residualInclusion i₀ g) at he
  rw [complexCliffordOrderedEvenBasis_val] at he
  exact he

variable [Nontrivial X]
  (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))

include hF

/-- The actual scalar relating the original axis involution and the normalized residual volume. -/
def residualVolumeScalar (i₀ : I) : ℂ := residualVolumePhase i₀ * ambientVolumeSign F hF

theorem residualVolumeScalar_sq (i₀ : I) :
    residualVolumeScalar F hF i₀ * residualVolumeScalar F hF i₀ = 1 := by
  unfold residualVolumeScalar
  rw [mul_mul_mul_comm, residualVolumePhase_sq, ambientVolumeSign_sq, one_mul]

theorem residualVolume_eq_smul_axis (ho : Odd (Fintype.card I)) (i₀ : I) :
    residualVolume F i₀ = residualVolumeScalar F hF i₀ • axisInvolution F i₀ := by
  rw [residualVolume_eq_axis_mul_volume F ho i₀, volume_eq_ambientVolumeSign F hF,
    mul_smul_comm, mul_one, smul_smul]
  rfl

theorem residualVolume_covariant (ho : Odd (Fintype.card I)) (i₀ : I)
    (g : spinGroup (residualForm i₀)) (v : X) :
    residualVolume F i₀ (fullRepresentation F (residualInclusion i₀ g) v) =
      fullRepresentation F (residualInclusion i₀ g) (residualVolume F i₀ v) := by
  rw [residualVolume_eq_smul_axis F hF ho i₀]
  simp only [LinearMap.smul_apply, axisInvolution_covariant, map_smul]

/-- The normalized residual volume gives genuine residual Spin subrepresentations. -/
def residualVolumeSubrepresentation (ho : Odd (Fintype.card I)) (i₀ : I) (γ : ℂ) :
    Subrepresentation ((fullRepresentation F).comp (residualInclusion i₀)) where
  toSubmodule := (residualVolume F i₀).eigenspace γ
  apply_mem_toSubmodule g v hv := by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change residualVolume F i₀ (fullRepresentation F (residualInclusion i₀ g) v) =
      γ • fullRepresentation F (residualInclusion i₀ g) v
    rw [residualVolume_covariant F hF ho i₀, hv, map_smul]

/-- The original axis label has the exact normalized residual-volume label. -/
theorem residualVolume_eigenspace_eq_axis (ho : Odd (Fintype.card I)) (i₀ : I) (ε : ℂ) :
    (residualVolume F i₀).eigenspace (residualVolumeScalar F hF i₀ * ε) =
      (axisInvolution F i₀).eigenspace ε := by
  have hk : residualVolumeScalar F hF i₀ ≠ 0 := by
    intro hz
    have hs := residualVolumeScalar_sq F hF i₀
    rw [hz, zero_mul] at hs
    exact zero_ne_one hs
  ext v
  simp only [Module.End.mem_eigenspace_iff, residualVolume_eq_smul_axis F hF ho i₀,
    LinearMap.smul_apply, ← smul_smul]
  exact smul_right_inj hk

theorem axisSubrepresentation_eq_residualVolume (ho : Odd (Fintype.card I)) (i₀ : I) (ε : ℂ) :
    axisSubrepresentation F i₀ ε =
      residualVolumeSubrepresentation F hF ho i₀ (residualVolumeScalar F hF i₀ * ε) :=
  Subrepresentation.toSubmodule_injective (residualVolume_eigenspace_eq_axis F hF ho i₀ ε).symm

/-- The existing fibre projection has precisely this residual-volume character. -/
theorem axisProjectionIntertwiner_residualVolume (ho : Odd (Fintype.card I))
    (i₀ : I) (ε : ℂ) (hε : ε * ε = 1) (v : X) :
    axisProjectionIntertwiner F i₀ ε hε (residualVolume F i₀ v) =
      (residualVolumeScalar F hF i₀ * ε) • axisProjectionIntertwiner F i₀ ε hε v := by
  rw [residualVolume_eq_smul_axis F hF ho i₀, LinearMap.smul_apply, map_smul]
  change residualVolumeScalar F hF i₀ •
      involutionProjection (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε (axisInvolution F i₀ v) =
    (residualVolumeScalar F hF i₀ * ε) •
      involutionProjection (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε v
  rw [involutionProjection_involution, smul_smul]

/-- The original inducing fibre has the corresponding character of an actual real residual volume word. -/
theorem exists_residualVolume_fibre_character (ho : Odd (Fintype.card I))
    (i₀ : I) (ε : ℂ) :
    ∃ g : spinGroup (residualForm i₀),
      residualVolume F i₀ =
        Complex.I ^ cliffordMonomialSquareExponent (({i₀} : Finset I)ᶜ).card •
          fullRepresentation F (residualInclusion i₀ g) ∧
      (axisSubrepresentation F i₀ ε).toRepresentation g =
        ((Complex.I ^ cliffordMonomialSquareExponent (({i₀} : Finset I)ᶜ).card)⁻¹ *
          (residualVolumeScalar F hF i₀ * ε)) • 1 := by
  obtain ⟨g, hg⟩ := residualVolume_eq_spinOperator F ho i₀
  refine ⟨g, hg, ?_⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change fullRepresentation F (residualInclusion i₀ g) v.val =
    ((Complex.I ^ cliffordMonomialSquareExponent (({i₀} : Finset I)ᶜ).card)⁻¹ *
      (residualVolumeScalar F hF i₀ * ε)) • v.val
  have hv : axisInvolution F i₀ v.val = ε • v.val :=
    Module.End.mem_eigenspace_iff.mp v.property
  have hR : residualVolume F i₀ v.val = (residualVolumeScalar F hF i₀ * ε) • v.val := by
    rw [residualVolume_eq_smul_axis F hF ho i₀, LinearMap.smul_apply, hv, smul_smul]
  rw [hg, LinearMap.smul_apply] at hR
  have h := congrArg (fun w : X ↦
    (Complex.I ^ cliffordMonomialSquareExponent (({i₀} : Finset I)ᶜ).card)⁻¹ • w) hR
  simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_smul,
    LinearMap.smul_apply, Module.End.one_apply] using h

omit hF in
/-- Both normalized-volume eigenspaces are irreducible for the prescribed odd spin representation. -/
theorem odd_residualVolume_irreducible [Nontrivial I] (ho : Odd (Fintype.card I))
    (i₀ : I) (γ : ℂ) (hγ : γ * γ = 1) :
    IsIrreducible (residualVolumeSubrepresentation (oddCliffordAction ho)
      (oddCliffordAction_even_surjective ho) ho i₀ γ).toRepresentation := by
  let κ := residualVolumeScalar (oddCliffordAction ho) (oddCliffordAction_even_surjective ho) i₀
  have hκ : κ * κ = 1 := residualVolumeScalar_sq _ _ _
  have he : (κ * γ) * (κ * γ) = 1 := by rw [mul_mul_mul_comm, hκ, hγ, one_mul]
  have hlabel : κ * (κ * γ) = γ := by rw [← mul_assoc, hκ, one_mul]
  rw [← hlabel, ← axisSubrepresentation_eq_residualVolume]
  exact odd_residual_irreducible ho i₀ (κ * γ) he

end ClassicalFPP.SpinClifford
