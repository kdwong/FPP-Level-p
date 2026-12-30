import ClassicalFPP.SectionFiveMinusculeCoroots
import ClassicalFPP.SectionFiveTensorHighest

/-! Actual symplectic highest tensors from the positive-root dual presentation. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "P" => minusculePositiveAlgebra n
local notation "U" => UniversalEnvelopingAlgebra ℂ P
local notation "𝔈" => (Fin (n + 1) ⊕ Fin (n + 1) → ℂ)

private local instance : LieRingModule 𝔤 𝔈 := LieRingModule.compLieHom 𝔈 minusculeDefiningLieHom
private local instance : LieModule ℂ 𝔤 𝔈 := LieModule.compLieHom 𝔈 minusculeDefiningLieHom

theorem minusculePositive_isScalarTower (n : ℕ) :
    IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ (minusculePositiveAlgebra n))
      (Fin (n + 1) ⊕ Fin (n + 1) → ℂ) := by
  constructor
  intro c a x
  change minusculePositiveAction n (c • a) x = c • minusculePositiveAction n a x
  rw [map_smul, LinearMap.smul_apply]

theorem minusculePositive_ι_smul (X : P) (x : 𝔈) :
    (UniversalEnvelopingAlgebra.ι ℂ X : U) • x = minusculeDefiningLieHom (X : 𝔤) x := by
  change minusculePositiveAction n (UniversalEnvelopingAlgebra.ι ℂ X) x = _
  simp only [minusculePositiveAction, UniversalEnvelopingAlgebra.lift_ι_apply,
    LieHom.comp_apply, LieSubalgebra.coe_incl]

theorem exists_minuscule_tensor_highest_of_dual_presentation
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule 𝔤 M] [LieModule ℂ 𝔤 M]
    [Module U (Module.Dual ℂ M)] [IsScalarTower ℂ U (Module.Dual ℂ M)]
    (hcompat : ∀ (X : P) (φ : Module.Dual ℂ M),
      (UniversalEnvelopingAlgebra.ι ℂ X : U) • φ = ⁅(X : 𝔤), φ⁆)
    (μ : Weight (n + 1)) (hμ : Antitone μ) (l : Module.Dual ℂ M)
    (e : (U ⧸ minusculePositiveRelations n μ) ≃ₗ[U] Module.Dual ℂ M)
    (he : e ((minusculePositiveRelations n μ).mkQ 1) = l)
    (hH : ∀ Y : 𝔥, ⁅(Y : 𝔤), l⁆ = -(minusculeRowWeight (fun j ↦ (μ j : ℂ)) Y) • l)
    (s : Fin (n + 1) ⊕ Fin (n + 1))
    (hshift : Antitone (minusculeShift μ s) ∧ ∀ j, 0 ≤ minusculeShift μ s j) :
    ∃ t : M ⊗[ℂ] 𝔈, IsHighestWeightVector 𝔥 P
      (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight s) t := by
  letI := minusculePositive_isScalarTower n
  obtain ⟨a, ha, _⟩ := (minuscule_positive_quotient_map_iff n μ hμ s).mpr hshift
  let F : Module.Dual ℂ M →ₗ[U] 𝔈 := a.comp e.symm.toLinearMap
  let f : Module.Dual ℂ M →ₗ[ℂ] 𝔈 := F.restrictScalars ℂ
  have hfl : f l = Pi.single s 1 := by
    change a (e.symm l) = _
    rw [← he, e.symm_apply_apply, ha]
  have hgen : LieSubmodule.lieSpan ℂ P {l} = ⊤ := by
    have hg := minuscule_positive_presentation_cyclic n μ e.toLinearMap e.surjective hcompat
    change LieSubmodule.lieSpan ℂ P {e ((minusculePositiveRelations n μ).mkQ 1)} = ⊤ at hg
    rwa [he] at hg
  have hcov (X : 𝔤) (hX : X ∈ P) (φ : Module.Dual ℂ M) : ⁅X, f φ⁆ = f ⁅X, φ⁆ := by
    calc
      ⁅X, f φ⁆ = (UniversalEnvelopingAlgebra.ι ℂ (⟨X, hX⟩ : P) : U) • F φ :=
        (minusculePositive_ι_smul ⟨X, hX⟩ (F φ)).symm
      _ = F ((UniversalEnvelopingAlgebra.ι ℂ (⟨X, hX⟩ : P) : U) • φ) := (F.map_smul _ _).symm
      _ = f ⁅X, φ⁆ := congrArg F (hcompat ⟨X, hX⟩ φ)
  have hν (Y : 𝔥) : ⁅(Y : 𝔤), f l⁆ = minusculeSignedWeight s Y • f l := by
    rw [hfl]
    exact minusculeDefining_weight Y s
  have ht := exists_tensor_highestWeight_of_cyclic_dual_map (g := 𝔤) (M := M) (E := 𝔈) 𝔥 P
    (-minusculeRowWeight (fun j ↦ (μ j : ℂ))) (minusculeSignedWeight s) l hgen
    (fun Y X hX ↦ minusculeCartan_normalizes_positive n Y hX) f
    (by rw [hfl]; exact minuscule_basis_ne_zero s) hcov
    (fun Y ↦ by simpa only [LinearMap.neg_apply] using hH Y) hν
  simpa only [sub_neg_eq_add, add_comm] using ht

end ClassicalFPP.SectionFive
