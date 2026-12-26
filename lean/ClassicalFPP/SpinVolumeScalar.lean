import ClassicalFPP.SpinAxisSpan
import Mathlib.LinearAlgebra.FreeModule.Basic

noncomputable section

open Module Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]
  {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
  (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))

include hF

/-- Surjectivity of the even action makes the ambient volume central in every endomorphism. -/
theorem volume_commute_all (T : Module.End ℂ X) : Commute (volume F) T := by
  obtain ⟨a, rfl⟩ := hF T
  have h := normalizedCoordinateCliffordVolume_commute_even (form I) (Pi.basisFun ℂ I)
    form_ortho a.val a.property
  change F (normalizedCoordinateCliffordVolume (form I) (Pi.basisFun ℂ I)) * F a.val =
    F a.val * F (normalizedCoordinateCliffordVolume (form I) (Pi.basisFun ℂ I))
  simpa only [map_mul] using congrArg F h.eq

/-- The ambient normalized volume is a scalar sign on every nonzero module with surjective even action. -/
theorem exists_volume_scalar [Nontrivial X] :
    ∃ η : ℂ, η * η = 1 ∧ volume F = η • (1 : Module.End ℂ X) := by
  have hc : volume F ∈ Set.center (Module.End ℂ X) :=
    Semigroup.mem_center_iff.mpr (fun T ↦ (volume_commute_all F hF T).eq.symm)
  obtain ⟨η, _hη, hv⟩ := Module.End.mem_center_iff.mp hc
  have hv' : volume F = η • (1 : Module.End ℂ X) := by
    rw [hv]
    ext x
    rfl
  refine ⟨η, ?_, hv'⟩
  have hs := volume_square F
  rw [hv', smul_mul_smul_comm, one_mul] at hs
  apply smul_left_injective ℂ (one_ne_zero : (1 : Module.End ℂ X) ≠ 0)
  simpa only [one_smul] using hs

/-- The uniquely determined sign of the original ambient volume action. -/
def ambientVolumeSign [Nontrivial X] : ℂ := (exists_volume_scalar F hF).choose

theorem ambientVolumeSign_sq [Nontrivial X] : ambientVolumeSign F hF * ambientVolumeSign F hF = 1 :=
  (exists_volume_scalar F hF).choose_spec.1

theorem volume_eq_ambientVolumeSign [Nontrivial X] :
    volume F = ambientVolumeSign F hF • (1 : Module.End ℂ X) :=
  (exists_volume_scalar F hF).choose_spec.2

theorem ambientVolumeSign_eq_one_or_neg_one [Nontrivial X] :
    ambientVolumeSign F hF = 1 ∨ ambientVolumeSign F hF = -1 := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa only [pow_two, one_mul] using ambientVolumeSign_sq F hF

theorem ambientVolumeSign_unique [Nontrivial X] (η : ℂ)
    (hη : volume F = η • (1 : Module.End ℂ X)) : η = ambientVolumeSign F hF := by
  apply smul_left_injective ℂ (one_ne_zero : (1 : Module.End ℂ X) ≠ 0)
  exact hη.symm.trans (volume_eq_ambientVolumeSign F hF)

end ClassicalFPP.SpinClifford
