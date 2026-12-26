import ClassicalFPP.SectionFiveTensorHighest

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {g M E : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [AddCommGroup E] [Module ℂ E]
  [LieRingModule g M] [LieModule ℂ g M] [LieRingModule g E] [LieModule ℂ g E]

/-- Evaluating a highest-weight tensor on a covector which generates
the first contragredient factor under the positive root algebra gives
a nonzero vector in the second factor. Its weight is the sum of the
tensor weight and the weight of the covector. -/
theorem weightSpace_of_highestWeight_tensor
    (h n : LieSubalgebra ℂ g) (χ κ : Module.Dual ℂ h) (φ₀ : Module.Dual ℂ M)
    (hgen : LieSubmodule.lieSpan ℂ n {φ₀} = ⊤)
    (hκ : ∀ H : h, ⁅(H : g), φ₀⁆ = κ H • φ₀) (t : M ⊗[ℂ] E)
    (ht : IsHighestWeightVector h n χ t) :
    ∃ v : E, v ≠ 0 ∧ v ∈ LieModule.weightSpace E (χ + κ : Module.Dual ℂ h) := by
  let e := tensorDualHomLieEquiv (g := g) (M := M) (E := E)
  let F := e t
  have hF : F ≠ 0 := fun hz ↦ ht.1 (e.injective (hz.trans (e.map_zero).symm))
  have hN (X : g) (hX : X ∈ n) : ⁅X, F⁆ = 0 :=
    (e.toLieModuleHom.map_lie X t).symm.trans
      ((congrArg e (ht.2.2 X hX)).trans e.map_zero)
  refine ⟨F φ₀, fun hz ↦ hF (covariant_map_zero_of_cyclic n φ₀ hgen F hz hN),
    (LieModule.mem_weightSpace _ _).mpr ?_⟩
  intro H
  have hχ := (LieModule.mem_weightSpace _ _).mp ht.2.1 H
  have he : ⁅(H : g), F⁆ = χ H • F :=
    (e.toLieModuleHom.map_lie (H : g) t).symm.trans
      ((congrArg e hχ).trans (e.map_smul _ _))
  have hf := LinearMap.congr_fun he φ₀
  change ⁅(H : g), F φ₀⁆ - F ⁅(H : g), φ₀⁆ = χ H • F φ₀ at hf
  rw [hκ, F.map_smul] at hf
  exact (eq_add_of_sub_eq hf).trans (add_smul _ _ _).symm

end ClassicalFPP.SectionFive
