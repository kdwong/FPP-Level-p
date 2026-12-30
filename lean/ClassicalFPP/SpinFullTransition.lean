import SharedGK.Modules.Basic
import ClassicalFPP.SpinResidual
import ClassicalFPP.CoinducedSections

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped BigOperators

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I]
  {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X) (i₀ : I)

/-- Clifford multiplication by the distinguished unit vector is invertible on the full spin space. -/
theorem coordinate_bijective : Function.Bijective (coordinate F i₀) := by
  have hleft : Function.LeftInverse (fun v ↦ -coordinate F i₀ v) (coordinate F i₀) := by
    intro v
    change -(coordinate F i₀ (coordinate F i₀ v)) = v
    rw [coordinate_square_apply, neg_neg]
  have hright : Function.RightInverse (fun v ↦ -coordinate F i₀ v) (coordinate F i₀) := by
    intro v
    change coordinate F i₀ (-(coordinate F i₀ v)) = v
    rw [map_neg, coordinate_square_apply, neg_neg]
  exact ⟨hleft.injective, hright.surjective⟩

variable [LinearOrder I]

/-- The residual spin group commutes with multiplication by its fixed axis. -/
def residualAxisIntertwiner : IntertwiningMap
    ((fullRepresentation F).comp (residualInclusion i₀))
    ((fullRepresentation F).comp (residualInclusion i₀)) := by
  refine ⟨coordinate F i₀, fun g ↦ LinearMap.ext fun v ↦ ?_⟩
  have h := multiplication_covariant F (residualInclusion i₀ g) (Pi.basisFun ℂ I i₀) v
  rw [residual_fixes_coordinate] at h
  exact h

def residualAxisEquiv : Representation.Equiv
    ((fullRepresentation F).comp (residualInclusion i₀))
    ((fullRepresentation F).comp (residualInclusion i₀)) :=
  (residualAxisIntertwiner F i₀).ofBijective (coordinate_bijective F i₀)

/-- The full-spin end expression retains an arbitrary inducing-fibre projection. -/
def fullEndTransition (φ : X →ₗ[ℂ] Y) (x : ℂ) : X →ₗ[ℂ] Y :=
  (x + ((Fintype.card I - 1 : ℕ) : ℂ) / 2) • φ.comp (coordinate F i₀) -
    ∑ j ∈ Finset.univ.erase i₀, φ.comp ((rotation F i₀ j).comp (coordinate F j))

theorem fullEndTransition_eq (φ : X →ₗ[ℂ] Y) (x : ℂ) :
    fullEndTransition F i₀ φ x = x • φ.comp (coordinate F i₀) := by
  have hs : (∑ j ∈ Finset.univ.erase i₀,
      φ.comp ((rotation F i₀ j).comp (coordinate F j))) =
      (((Fintype.card I - 1 : ℕ) : ℂ) / 2) • φ.comp (coordinate F i₀) := by
    simp only [show ∀ j, (rotation F i₀ j).comp (coordinate F j) =
        (1 / 2 : ℂ) • coordinate F i₀ from fun j ↦ rotation_coordinate F i₀ j,
      LinearMap.comp_smul, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, div_eq_mul_inv, one_mul]
  rw [fullEndTransition, hs, ← sub_smul, add_sub_cancel_right]

variable (σ : Representation ℂ (spinGroup (residualForm i₀)) Y)
  (φ : IntertwiningMap ((fullRepresentation F).comp (residualInclusion i₀)) σ)

/-- Frobenius reciprocity lifts the full-spin transition with its actual fibre projection. -/
def fullEndSectionMap (x : ℂ) : IntertwiningMap (fullRepresentation F)
    (coind (residualInclusion i₀) σ) :=
  (coinducedIntertwiningEquiv (residualInclusion i₀) (fullRepresentation F) σ).symm
    (x • φ.comp (residualAxisIntertwiner F i₀))

theorem fullEndSectionMap_leftSection (x : ℂ) (v : X) (k : compactSpin I) :
    CompactSections.leftSection (residualInclusion i₀) σ (fullEndSectionMap F i₀ σ φ x v) k =
      x • φ (coordinate F i₀ (fullRepresentation F k⁻¹ v)) := rfl

theorem fullEndSectionMap_eq (x : ℂ) :
    fullEndSectionMap F i₀ σ φ x = x • fullEndSectionMap F i₀ σ φ 1 := by
  simp only [fullEndSectionMap, map_smul, one_smul]

/-- The computed end expression is its literal evaluation at the identity. -/
theorem fullEndSectionMap_evaluation (x : ℂ) (v : X) :
    (fullEndSectionMap F i₀ σ φ x v).val 1 = fullEndTransition F i₀ φ.toLinearMap x v := by
  rw [fullEndTransition_eq]
  change x • φ (coordinate F i₀ (fullRepresentation F 1 v)) = x • φ (coordinate F i₀ v)
  rw [map_one, Module.End.one_apply]

theorem fullEndSectionMap_ne_zero (hφ : φ ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    fullEndSectionMap F i₀ σ φ x ≠ 0 := by
  intro h
  have hc := congrArg (coinducedIntertwiningEquiv (residualInclusion i₀) (fullRepresentation F) σ) h
  simp only [fullEndSectionMap, LinearEquiv.apply_symm_apply, map_zero] at hc
  have hf : φ.comp (residualAxisIntertwiner F i₀) ≠ 0 := by
    intro hf
    apply hφ
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := (coordinate_bijective F i₀).surjective v
    exact congrArg (fun T : IntertwiningMap
      ((fullRepresentation F).comp (residualInclusion i₀)) σ ↦ T u) hf
  exact smul_ne_zero hx hf hc

end ClassicalFPP.SpinClifford
