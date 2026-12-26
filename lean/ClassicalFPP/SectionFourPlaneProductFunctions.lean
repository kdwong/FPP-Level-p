import ClassicalFPP.SectionFourPlaneProjectiveModes
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! The uniform-norm coefficient space for a finite family of
projective lines. -/

noncomputable section

open Function
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable (I : Type*) [DecidableEq I]

/-- Continuous functions on the product of circles that are even in each
coordinate and vanish whenever any coordinate is the base point $1$. -/
def planeProductFunctions : Submodule ℂ C(I → Circle, ℂ) where
  carrier := {f | (∀ x i, f (update x i (-x i)) = f x) ∧ ∀ x i, x i = 1 → f x = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  add_mem' := fun hf hg ↦ ⟨fun x i ↦ by simp only [ContinuousMap.add_apply, hf.1 x i, hg.1 x i],
    fun x i hi ↦ by simp only [ContinuousMap.add_apply, hf.2 x i hi, hg.2 x i hi, add_zero]⟩
  smul_mem' := fun c f hf ↦ ⟨fun x i ↦ by simp only [ContinuousMap.smul_apply, hf.1 x i],
    fun x i hi ↦ by simp only [ContinuousMap.smul_apply, hf.2 x i hi, smul_zero]⟩

variable {I}

/-- Restriction to a single circle, fixing all the other coordinates. -/
def planeProductSlice [Finite I] (x : I → Circle) (i : I) :
    planeProductFunctions I →L[ℂ] planeBasedEvenFunctions :=
  ((ContinuousMap.compCLM ℂ ℂ ⟨fun z ↦ update x i z,
    continuous_const.update i continuous_id⟩).comp (planeProductFunctions I).subtypeL).codRestrict
      planeBasedEvenFunctions (fun f ↦ by
        constructor
        · exact f.property.2 (update x i 1) i (update_self i 1 x)
        · intro z
          change f.val (update x i (-z)) = f.val (update x i z)
          have h := f.property.1 (update x i z) i
          simpa only [update_self, update_idem] using h)

@[simp] theorem planeProductSlice_apply [Finite I] (x : I → Circle) (i : I)
    (f : planeProductFunctions I) (z : Circle) :
    (planeProductSlice x i f).val z = f.val (update x i z) :=
  rfl

variable [Fintype I]

private def planeProductCoordinate (i : I) :
    planeBasedEvenFunctions →L[ℂ] C(I → Circle, ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ ⟨fun x : I → Circle ↦ x i, continuous_apply i⟩).comp
    planeBasedEvenFunctions.subtypeL

private def planeProductAmbient :
    ContinuousMultilinearMap ℂ (fun _ : I ↦ ↥planeBasedEvenFunctions) C(I → Circle, ℂ) :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ I C(I → Circle, ℂ)).compContinuousLinearMap
    planeProductCoordinate

@[simp] private theorem planeProductAmbient_apply (f : I → ↥planeBasedEvenFunctions) (x : I → Circle) :
    planeProductAmbient f x = ∏ i, (f i).val (x i) := by
  simp only [planeProductAmbient, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousMap.prod_apply]
  rfl

/-- The product of one coefficient from each plane, considered as a
continuous multilinear map into the joint coefficient space. -/
def planeProductTensor :
    ContinuousMultilinearMap ℂ (fun _ : I ↦ ↥planeBasedEvenFunctions) (planeProductFunctions I) :=
  planeProductAmbient.codRestrict (planeProductFunctions I) (fun f ↦ by
    constructor
    · intro x i
      simp only [planeProductAmbient_apply]
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        rw [update_self, (f i).property.2]
      · rw [update_of_ne h]
    · intro x i hi
      rw [planeProductAmbient_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hi ▸ (f i).property.1))

@[simp] theorem planeProductTensor_apply (f : I → ↥planeBasedEvenFunctions) (x : I → Circle) :
    (planeProductTensor f).val x = ∏ i, (f i).val (x i) :=
  planeProductAmbient_apply f x

/-- The joint Laurent mode with the specified integer index in each
plane. -/
def planeProductMode (m : I → ℤ) : planeProductFunctions I :=
  planeProductTensor (fun i ↦ planeProjectiveMode (m i))

/-- The algebraic span of the joint Laurent modes. -/
def planeProductModeSpan : Submodule ℂ (planeProductFunctions I) :=
  Submodule.span ℂ (Set.range (planeProductMode (I := I)))

end ClassicalFPP.SectionFour.RealPlane

