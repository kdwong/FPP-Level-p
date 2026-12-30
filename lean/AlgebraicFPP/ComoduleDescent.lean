import ClassicalFPP.InjectiveCorestriction
import ClassicalFPP.CorestrictionTensor

/-! Descent of rational representations along an injective homomorphism of coordinate algebras. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule
variable {A B U V : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Descent is equivalent to containment of the coaction in the
tensor product with the smaller coordinate algebra. -/
theorem exists_corestrict_of_range (φ : A →ₗc[ℂ] B) (hi : Function.Injective φ)
    (c : TauCeti.Comodule ℂ B V)
    (hr : ∀ v, c.coact v ∈ LinearMap.range (φ.toLinearMap.lTensor V)) :
    ∃ d : TauCeti.Comodule ℂ A V, corestrictRationalComodule φ d = c := by
  have hinj : Function.Injective (φ.toLinearMap.lTensor V) :=
    TensorProduct.map_injective_of_flat_flat LinearMap.id φ.toLinearMap Function.injective_id hi
  let e := LinearEquiv.ofInjective (φ.toLinearMap.lTensor V) hinj
  let ρ := e.symm.toLinearMap.comp (c.coact.codRestrict _ hr)
  have he : (φ.toLinearMap.lTensor V).comp ρ = c.coact := by
    apply LinearMap.ext
    intro v
    exact congrArg Subtype.val (e.apply_symm_apply ⟨c.coact v,hr v⟩)
  let d : TauCeti.Comodule ℂ A V :=
    { coact := ρ
      coassoc := by
        apply LinearMap.ext
        intro v
        have h := LinearMap.congr_fun c.coassoc v
        rw [← he] at h
        simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at h ⊢
        rw [LinearMap.assoc_rTensor_lTensor_comp] at h
        apply TensorProduct.map_injective_of_flat_flat LinearMap.id
          (TensorProduct.map φ.toLinearMap φ.toLinearMap) Function.injective_id
          (TensorProduct.map_injective_of_flat_flat φ.toLinearMap φ.toLinearMap hi hi)
        rw [h,← LinearMap.lTensor_def,← LinearMap.lTensor_comp_apply,
          ← φ.map_comp_comul,LinearMap.lTensor_comp_apply]
      lTensor_counit_comp_coact := by
        have h := c.lTensor_counit_comp_coact
        rw [← he,← LinearMap.comp_assoc,← LinearMap.lTensor_comp,φ.counit_comp] at h
        exact h }
  exact ⟨d,TauCeti.Comodule.ext he⟩

theorem image_in_coordinate_range (φ : A →ₗc[ℂ] B)
    (c : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ B V)
    (f : letI := corestrictRationalComodule φ c; letI := d; Hom ℂ B U V)
    (v : U) : d.coact (f v) ∈ LinearMap.range (φ.toLinearMap.lTensor V) := by
  letI := corestrictRationalComodule φ c
  letI := d
  refine ⟨f.toLinearMap.rTensor A (c.coact v),?_⟩
  rw [LinearMap.lTensor_rTensor_comm]
  exact f.map_coact_apply v

end ClassicalFPP.CompactFactor
