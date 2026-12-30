import ClassicalFPP.ProductCoordinateBialgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Stabilizer equations under an exterior product of affine groups. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen

variable {A B C D E : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D] [CommRing E] [Algebra ℂ E]
  (e : A ⊗[ℂ] B ≃ₐ[ℂ] C) (d : D ⊗[ℂ] B ≃ₐ[ℂ] E) (p : A →ₐ[ℂ] D) (hp : Function.Surjective p)
  (f : C →ₐ[ℂ] E) (hf : ∀ x y, f (e (x ⊗ₜ[ℂ] y)) = d (p x ⊗ₜ[ℂ] y))

include hp hf

theorem tensor_quotient_surjective : Function.Surjective f := by
  intro z
  obtain ⟨u,rfl⟩ := d.surjective z
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨0,by rw [map_zero,map_zero]⟩
  | add x y hx hy =>
    obtain ⟨v,hv⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨v+w,by rw [map_add,map_add,hv,hw]⟩
  | tmul x y =>
    obtain ⟨a,rfl⟩ := hp x
    exact ⟨_,hf a y⟩

/-- An algebra map out of the product factors through the product
quotient precisely when its first restriction factors through the first quotient. -/
theorem tensor_quotient_ker {S : Type} [CommRing S] [Algebra ℂ S]
    (φ : C →ₐ[ℂ] S) (i : A →ₐ[ℂ] C) (hi : ∀ x, e (x ⊗ₜ[ℂ] 1) = i x) :
    RingHom.ker f.toRingHom ≤ RingHom.ker φ.toRingHom ↔
      RingHom.ker p.toRingHom ≤ RingHom.ker (φ.comp i).toRingHom := by
  constructor
  · intro h x hx
    change p x = 0 at hx
    change φ (i x) = 0
    apply h
    change f (i x) = 0
    rw [← hi,hf,hx,TensorProduct.zero_tmul,map_zero]
  intro h
  let l := p.liftOfSurjective hp (φ.comp i) h
  let r := (φ.comp e.toAlgHom).comp Algebra.TensorProduct.includeRight
  let ψ := (Algebra.TensorProduct.lift l r (fun x y ↦ Commute.all _ _)).comp d.symm.toAlgHom
  have he : ψ.comp f = φ := by
    apply AlgHom.ext
    intro u
    obtain ⟨t,rfl⟩ := e.surjective u
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul x y =>
      rw [AlgHom.comp_apply,hf]
      change Algebra.TensorProduct.lift l r (fun _ _ ↦ Commute.all _ _) (d.symm (d (p x ⊗ₜ[ℂ] y))) = _
      rw [AlgEquiv.symm_apply_apply,Algebra.TensorProduct.lift_tmul]
      have hl : l (p x) = φ (i x) := AlgHom.liftOfSurjective_apply _ _ _ _ _
      rw [hl,← hi]
      change φ (e (x ⊗ₜ[ℂ] 1)) * φ (e (1 ⊗ₜ[ℂ] y)) = _
      rw [← map_mul,← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  intro u hu
  change f u = 0 at hu
  change φ u = 0
  rw [← he,AlgHom.comp_apply,hu,map_zero]

end ClassicalFPP.SectionTen
