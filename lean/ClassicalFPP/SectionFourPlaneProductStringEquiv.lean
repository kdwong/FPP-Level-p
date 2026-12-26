import ClassicalFPP.SectionFourPlaneProductCompactFourier
import ClassicalFPP.SectionFourPlaneProjectiveStringEquiv
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! The compact-finite coefficient of a finite product of real planes. -/

noncomputable section

open Function Module Langlands.RealCoveringGroups
open scoped PiTensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "T" => (PiTensorProduct ℂ (fun _ : I ↦ planeDiscreteCarrier))
local notation "V" => planeProductFunctions I
local notation "W" => (kFiniteVectors (planeProductCompactAction (I := I))).toSubmodule

private def jointStringIndex (u : I → Bool × ℕ) : {a : I → ℤ // ∀ i, a i ≠ 0} :=
  ⟨fun i ↦ (planeProjectiveStringIndices (u i)).val,
    fun i ↦ (planeProjectiveStringIndices (u i)).property⟩

private theorem jointStringIndex_injective :
    Injective (jointStringIndex (I := I)) := by
  intro u v h
  funext i
  apply planeProjectiveStringIndices.injective
  apply Subtype.ext
  exact congrArg (fun a : {a : I → ℤ // ∀ i, a i ≠ 0} ↦ a.val i) h

private theorem jointStringIndex_surjective :
    Surjective (jointStringIndex (I := I)) := by
  intro a
  refine ⟨fun i ↦ planeProjectiveStringIndices.symm ⟨a.val i, a.property i⟩, Subtype.ext ?_⟩
  funext i
  exact congrArg Subtype.val (planeProjectiveStringIndices.apply_symm_apply ⟨a.val i, a.property i⟩)

private def jointStringVector (u : I → Bool × ℕ) : V :=
  planeProductTensor (fun i ↦ planeProjectiveStringVector (u i).1 (u i).2)

private def jointStringScale (u : I → Bool × ℕ) : ℂˣ :=
  ∏ i, Units.mk0 ((u i).2.factorial : ℂ) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private theorem jointStringVector_eq (u : I → Bool × ℕ) :
    jointStringVector u = (jointStringScale u : ℂ) • planeProductMode (jointStringIndex u).val := by
  have hscale := map_prod (Units.coeHom ℂ)
    (fun i ↦ Units.mk0 ((u i).2.factorial : ℂ) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    Finset.univ
  change (jointStringScale u : ℂ) = _ at hscale
  rw [hscale]
  simp only [jointStringVector, planeProjectiveStringVector, Units.coeHom_apply,
    Units.val_mk0, planeProductMode, jointStringIndex, planeProjectiveStringIndices_val]
  exact (planeProductTensor (I := I)).toMultilinearMap.map_smul_univ _ _

private theorem jointStringVector_independent :
    LinearIndependent ℂ (jointStringVector (I := I)) := by
  rw [show jointStringVector (I := I) =
      (fun u ↦ (jointStringScale u : ℂ) • planeProductMode (jointStringIndex u).val) from
        funext jointStringVector_eq]
  have h : LinearIndependent ℂ (fun u : I → Bool × ℕ ↦ planeProductMode (jointStringIndex u).val) :=
    planeProductMode_linearIndependent.comp jointStringIndex jointStringIndex_injective
  exact h.units_smul jointStringScale

private theorem jointStringVector_span :
    Submodule.span ℂ (Set.range (jointStringVector (I := I))) = W := by
  rw [planeProductCompactFinite_eq_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    rw [jointStringVector_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    by_cases ha : ∀ i, a i ≠ 0
    · obtain ⟨u, hu⟩ := jointStringIndex_surjective (⟨a, ha⟩ : {a : I → ℤ // ∀ i, a i ≠ 0})
      have h := Submodule.smul_mem (Submodule.span ℂ (Set.range (jointStringVector (I := I))))
        (↑((jointStringScale u)⁻¹) : ℂ) (Submodule.subset_span ⟨u, rfl⟩)
      rw [jointStringVector_eq, hu, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h
      exact h
    · push Not at ha
      obtain ⟨i, hi⟩ := ha
      have hzero : planeProductMode a = 0 := by
        apply Subtype.ext
        ext x
        rw [planeProductMode, planeProductTensor_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, planeProjectiveMode_apply])
      rw [hzero]
      exact Submodule.zero_mem _

private def planeDiscreteTensorBasis : Basis (I → Bool × ℕ) ℂ T :=
  Basis.piTensorProduct (fun _ ↦ Finsupp.basisSingleOne)

private theorem planeDiscreteTensorBasis_apply (u : I → Bool × ℕ) :
    planeDiscreteTensorBasis u =
      PiTensorProduct.tprod ℂ (fun i ↦ planeDiscreteBasis (u i).1 (u i).2) := by
  rw [planeDiscreteTensorBasis, Basis.piTensorProduct_apply]
  rfl

/-- The tensor product of the degree-two discrete planes is the entire
compact-finite subspace of the product of the projective-line realizations. -/
def planeProductStringEquiv : T ≃ₗ[ℂ] W :=
  (planeDiscreteTensorBasis (I := I)).repr.trans
    (jointStringVector_independent.linearCombinationEquiv.trans
      (LinearEquiv.ofEq _ _ jointStringVector_span))

/-- On every elementary tensor the compact-finite equivalence is the product
of the individual degree-two projective-line equivalences. -/
theorem planeProductStringEquiv_tprod (v : I → planeDiscreteCarrier) :
    (planeProductStringEquiv (PiTensorProduct.tprod ℂ v)).val =
      planeProductTensor (fun i ↦ planeProjectiveStringMap (v i)) := by
  let F := PiTensorProduct.lift ((planeProductTensor (I := I)).toMultilinearMap.compLinearMap
    (fun _ ↦ planeProjectiveStringMap))
  have h : (W).subtype.comp (planeProductStringEquiv (I := I)).toLinearMap = F := by
    apply (planeDiscreteTensorBasis (I := I)).ext
    intro u
    have h₁ : ((W).subtype.comp (planeProductStringEquiv (I := I)).toLinearMap)
        (planeDiscreteTensorBasis u) = jointStringVector u := by
      change Finsupp.linearCombination ℂ jointStringVector
        (planeDiscreteTensorBasis.repr (planeDiscreteTensorBasis u)) = _
      rw [Basis.repr_self, Finsupp.linearCombination_single, one_smul]
    rw [h₁, planeDiscreteTensorBasis_apply, PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.compLinearMap_apply, planeProjectiveStringMap_basis, jointStringVector]
    rfl
  have hv := LinearMap.congr_fun h (PiTensorProduct.tprod ℂ v)
  rwa [PiTensorProduct.lift.tprod] at hv

end ClassicalFPP.SectionFour.RealPlane
