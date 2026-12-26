import ClassicalFPP.SectionFiveMinusculeRootCoordinates
import ClassicalFPP.SectionFiveQuaternionicWeightCoordinates

/-! Transport of type-C root coordinates to the original quaternionic full Cartan. -/

noncomputable section

set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "H" => quaternionicFullCartan ε hε
local notation "h" => minusculeCartan (I := Idx)
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "f" => quaternionicFullCartanEquiv ε hε

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

/-- Transport of full-Cartan weights to the standard complex symplectic Cartan. -/
def quaternionicFullWeightToMinuscule :
    Module.Dual ℂ H ≃ₗ[ℂ] Module.Dual ℂ h :=
  (f).symm.toLinearEquiv.dualMap

theorem quaternionicFullWeightToMinuscule_apply
    (μ : Module.Dual ℂ H) (Z : h) :
    quaternionicFullWeightToMinuscule p q μ Z = μ ((f).symm Z) := rfl

theorem quaternionicFullWeightToMinuscule_symm_apply
    (ν : Module.Dual ℂ h) (T : H) :
    (quaternionicFullWeightToMinuscule p q).symm ν T = ν ((f) T) := rfl

theorem quaternionicFullRootSpace_mem_iff (ν : Module.Dual ℂ h) (X : G) :
    X ∈ rootSpace H ((quaternionicFullWeightToMinuscule p q).symm ν : H → ℂ) ↔
      (E) X ∈ rootSpace h (ν : h → ℂ) := by
  change X ∈ rootSpace H (fun T ↦ ν ((f) T)) ↔ _
  exact quaternionicRootSpace_mem_iff ε hε ν X

theorem quaternionicFullWeightToMinuscule_basis (i : Idx) :
    quaternionicFullWeightToMinuscule p q (originalQuaternionicFullWeightBasis p q i) =
      minusculeFullWeightBasis i := by
  ext Z
  change originalQuaternionicFullWeightBasis p q i ((f).symm Z) =
    minusculeFullWeightBasis i Z
  rw [originalQuaternionicFullWeightBasis_eval, minusculeFullWeightBasis_eval]
  simp only [LieEquiv.apply_symm_apply]
  rfl

theorem quaternionicFullRoot_to_minuscule (α : (H).root) :
    ∃ β : (h).root,
      β.1.toLinear = quaternionicFullWeightToMinuscule p q α.1.toLinear := by
  let F := quaternionicFullWeightToMinuscule p q
  let μ : Module.Dual ℂ h := F α.1.toLinear
  obtain ⟨X, hX, hXne⟩ := α.1.exists_ne_zero
  have hμback : F.symm μ = α.1.toLinear := F.symm_apply_apply _
  have hX' : (E) X ∈ rootSpace h (μ : h → ℂ) := by
    apply (quaternionicFullRootSpace_mem_iff p q μ X).mp
    rw [hμback]
    exact hX
  have hspace : rootSpace h (μ : h → ℂ) ≠ ⊥ := by
    intro hz
    have hEX : (E) X = 0 := by simpa only [hz, LieSubmodule.mem_bot] using hX'
    exact hXne ((E).injective (hEX.trans (E).map_zero.symm))
  have hμne : μ ≠ 0 := by
    intro hz
    apply root_linear_ne_zero H α
    apply F.injective
    exact hz.trans F.map_zero.symm
  exact ⟨rootOfLinear h μ hspace hμne, rfl⟩

theorem minusculeRoot_to_quaternionic (β : (h).root) :
    ∃ α : (H).root,
      α.1.toLinear = (quaternionicFullWeightToMinuscule p q).symm β.1.toLinear := by
  let F := quaternionicFullWeightToMinuscule p q
  let ν : Module.Dual ℂ h := β.1.toLinear
  let μ : Module.Dual ℂ H := F.symm ν
  obtain ⟨Y, hY, hYne⟩ := β.1.exists_ne_zero
  change Y ∈ rootSpace h (ν : h → ℂ) at hY
  let X : G := (E).symm Y
  have hX : X ∈ rootSpace H (μ : H → ℂ) := by
    apply (quaternionicFullRootSpace_mem_iff p q ν X).mpr
    simpa only [X, LieEquiv.apply_symm_apply] using hY
  have hspace : rootSpace H (μ : H → ℂ) ≠ ⊥ := by
    intro hz
    have hXzero : X = 0 := by simpa only [hz, LieSubmodule.mem_bot] using hX
    have hYzero := congrArg (E) hXzero
    exact hYne (by simpa only [X, LieEquiv.apply_symm_apply, map_zero] using hYzero)
  have hμne : μ ≠ 0 := by
    intro hz
    apply root_linear_ne_zero h β
    apply F.symm.injective
    exact hz.trans F.symm.map_zero.symm
  exact ⟨rootOfLinear H μ hspace hμne, rfl⟩

theorem quaternionicFullWeightToMinuscule_signedBasis (s : Idx ⊕ Idx) :
    quaternionicFullWeightToMinuscule p q
      (SectionFour.signedCoordinateVector (originalQuaternionicFullWeightBasis p q) s) =
        SectionFour.signedCoordinateVector (minusculeFullWeightBasis (I := Idx)) s := by
  cases s <;>
    simp [SectionFour.signedCoordinateVector,
      quaternionicFullWeightToMinuscule_basis]

/-- The roots of the actual original quaternionic full Cartan are exactly
the type-C roots in its coordinate dual basis. -/
theorem originalQuaternionicFull_rootSystem_range :
    Set.range (IsKilling.rootSystem H).root =
      SectionFour.symplecticCoordinateRoots (originalQuaternionicFullWeightBasis p q) := by
  let F := quaternionicFullWeightToMinuscule p q
  ext ν
  constructor
  · rintro ⟨α, rfl⟩
    obtain ⟨β, hβ⟩ := quaternionicFullRoot_to_minuscule p q α
    have hm : F α.1.toLinear ∈
        SectionFour.symplecticCoordinateRoots (minusculeFullWeightBasis (I := Idx)) := by
      rw [← hβ, ← minuscule_rootSystem_range]
      exact ⟨β, rfl⟩
    obtain ⟨s, t, hst, he⟩ := hm
    refine ⟨s, t, hst, ?_⟩
    apply F.injective
    rw [map_sub, quaternionicFullWeightToMinuscule_signedBasis,
      quaternionicFullWeightToMinuscule_signedBasis]
    exact he
  · rintro ⟨s, t, hst, rfl⟩
    have hm : SectionFour.signedCoordinateVector
        (minusculeFullWeightBasis (I := Idx)) s -
          SectionFour.signedCoordinateVector
            (minusculeFullWeightBasis (I := Idx)) t ∈
        Set.range (IsKilling.rootSystem h).root := by
      rw [minuscule_rootSystem_range]
      exact ⟨s, t, hst, rfl⟩
    obtain ⟨β, hβ⟩ := hm
    obtain ⟨α, hα⟩ := minusculeRoot_to_quaternionic p q β
    refine ⟨α, ?_⟩
    apply F.injective
    rw [map_sub, quaternionicFullWeightToMinuscule_signedBasis,
      quaternionicFullWeightToMinuscule_signedBasis]
    have hf : F α.1.toLinear = β.1.toLinear := by
      rw [hα, F.apply_symm_apply]
    exact hf.trans hβ

end ClassicalFPP.SectionFive
