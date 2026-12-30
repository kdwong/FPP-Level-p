import ClassicalFPP.SectionFiveQuaternionicFullTensorCharacterWeights
import ClassicalFPP.SectionFourReductiveProductWitness

/-! Simultaneous torus weights under a rational compact isomorphism. -/

noncomputable section
open LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.RationalComodule

theorem preimage_character_of_bijective {A U V : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ A V)
    {I : Type*} :
    letI := c
    letI := d
    ∀ (F : Hom ℂ A U V), Function.Bijective F.toLinearMap →
      ∀ (p : I → A →ₐ[ℂ] ℂ) (χ : I → ℂ) (v : V), v ≠ 0 →
      (∀ i, atPoint (p i) d v = χ i • v) →
    ∃ w : U, w ≠ 0 ∧ F.toLinearMap w = v ∧ ∀ i, atPoint (p i) c w = χ i • w := by
  letI := c
  letI := d
  intro F hF p χ v hv h
  obtain ⟨w,hw⟩ := hF.2 v
  refine ⟨w,fun hz ↦ hv (hw.symm.trans ((congrArg F.toLinearMap hz).trans F.toLinearMap.map_zero)),
    hw,fun i ↦ hF.1 ?_⟩
  rw [← atPoint_natural (p i) F.toLinearMap F.map_coact w,map_smul,hw]
  exact h i

end ClassicalFPP.RationalComodule
