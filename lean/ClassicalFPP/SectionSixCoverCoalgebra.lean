import ClassicalFPP.SectionSixDeterminantRoot
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-! Coalgebra structure on the double cover. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.DeterminantRoot

open Coalgebra Bialgebra
section Naturality
variable {D T : Type*} [CommRing D] [Bialgebra ℂ D] [CommRing T] [Algebra ℂ T]
  (f : D →ₗ[ℂ] T) (p : T →ₗ[ℂ] T ⊗[ℂ] T) (q : T →ₗ[ℂ] ℂ)

private theorem natural_coassoc
    (hp : p.comp f = (TensorProduct.map f f).comp comul) (x : D) :
    TensorProduct.assoc ℂ T T T (p.rTensor T (p (f x))) = p.lTensor T (p (f x)) := by
  have h : p (f x) = TensorProduct.map f f (comul x) := LinearMap.congr_fun hp _
  have hx := congrArg (TensorProduct.map f (TensorProduct.map f f)) (coassoc_apply (R := ℂ) x)
  rw [TensorProduct.map_map_assoc] at hx
  rw [h]
  simp only [LinearMap.rTensor, LinearMap.lTensor, TensorProduct.map_map, hp,
    LinearMap.comp_id, LinearMap.id_comp] at hx ⊢
  exact hx

private theorem natural_right
    (hp : p.comp f = (TensorProduct.map f f).comp comul)
    (hq : q.comp f = counit) (x : D) :
    q.rTensor T (p (f x)) = 1 ⊗ₜ[ℂ] f x := by
  have h : p (f x) = TensorProduct.map f f (comul x) := LinearMap.congr_fun hp _
  have hx := congrArg (f.lTensor ℂ) (rTensor_counit_comul (R := ℂ) x)
  rw [h]
  simp only [LinearMap.rTensor, LinearMap.lTensor, TensorProduct.map_map, hq,
    LinearMap.comp_id, LinearMap.id_comp, TensorProduct.map_tmul, LinearMap.id_apply] at hx ⊢
  exact hx

private theorem natural_left
    (hp : p.comp f = (TensorProduct.map f f).comp comul)
    (hq : q.comp f = counit) (x : D) :
    q.lTensor T (p (f x)) = f x ⊗ₜ[ℂ] 1 := by
  have h : p (f x) = TensorProduct.map f f (comul x) := LinearMap.congr_fun hp _
  have hx := congrArg (f.rTensor ℂ) (lTensor_counit_comul (R := ℂ) x)
  rw [h]
  simp only [LinearMap.rTensor, LinearMap.lTensor, TensorProduct.map_map, hq,
    LinearMap.comp_id, LinearMap.id_comp, TensorProduct.map_tmul, LinearMap.id_apply] at hx ⊢
  exact hx
end Naturality

variable {D : Type*} [CommRing D] [HopfAlgebra ℂ D] (a : GroupLike ℂ D)
local notation "T" => Ring a.val
local notation "ι" => incl a.val
local notation "u" => z a.val

/-- The determinant root is group-like. -/
def coproduct : T →ₐ[ℂ] T ⊗[ℂ] T :=
  lift a.val ((Algebra.TensorProduct.map ι ι).comp (comulAlgHom ℂ D)) (u ⊗ₜ[ℂ] u) (by
    rw [Algebra.TensorProduct.tmul_pow, z_sq, AlgHom.comp_apply]
    change _ = Algebra.TensorProduct.map ι ι (comul (R := ℂ) a.val)
    rw [a.isGroupLikeElem_val.comul_eq_tmul_self, Algebra.TensorProduct.map_tmul])

def augmentation : T →ₐ[ℂ] ℂ :=
  lift a.val (counitAlgHom ℂ D) 1 (by rw [one_pow]; exact a.isGroupLikeElem_val.counit_eq_one.symm)

theorem coproduct_incl :
    (coproduct a).toLinearMap.comp (incl a.val).toLinearMap =
      (TensorProduct.map (incl a.val).toLinearMap (incl a.val).toLinearMap).comp comul := by
  apply LinearMap.ext
  intro x
  change coproduct a (incl a.val x) = _
  rw [coproduct, lift_incl]
  rfl

theorem augmentation_incl :
    (augmentation a).toLinearMap.comp (incl a.val).toLinearMap = counit := by
  apply LinearMap.ext
  intro x
  change augmentation a (incl a.val x) = _
  rw [augmentation, lift_incl]
  rfl

@[instance_reducible] def bialgebra : Bialgebra ℂ T :=
  Bialgebra.ofAlgHom (coproduct a) (augmentation a)
    (hom_ext _ (natural_coassoc (incl a.val).toLinearMap (coproduct a).toLinearMap
      (coproduct_incl a)) (by
        simp only [AlgHom.comp_apply, coproduct, lift_z, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul]))
    (hom_ext _ (natural_right (incl a.val).toLinearMap (coproduct a).toLinearMap
      (augmentation a).toLinearMap (coproduct_incl a) (augmentation_incl a)) (by
        simp only [AlgHom.comp_apply, coproduct, lift_z, augmentation,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.lid_symm_apply]))
    (hom_ext _ (natural_left (incl a.val).toLinearMap (coproduct a).toLinearMap
      (augmentation a).toLinearMap (coproduct_incl a) (augmentation_incl a)) (by
        simp only [AlgHom.comp_apply, coproduct, lift_z, augmentation,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.rid_symm_apply]))

end ClassicalFPP.SectionSix.DeterminantRoot
