import SharedGK.Modules.Basic
import ClassicalFPP.ZuckermanProductCompact
import ClassicalFPP.LieRestrictionIsomorphism

noncomputable section

open CategoryTheory LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct RingTheory.LinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local implicit_reducible] inflate restrictCompact restrictLieFunctor
attribute [local implicit_reducible] zuckermanFunctor productPairTensorRight

universe u

variable {A B C g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing C] [HopfAlgebra ℝ C] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) g} [Q.Presentation]
  (T : GKCoordinates (ℂ ⊗[ℝ] C) h) [T.Presentation] (r : GKCoordinates.CompactRestriction P Q)

local notation "PP" => productPairCoordinates P T
local notation "QQ" => productPairCoordinates Q T
local notation "rr" => productPairCoordinates_restrictFirst P T r

open ProductZuckerman
attribute [local instance] ProductZuckerman.productCoordinatePointGroup

section RestrictExteriorLie

variable {h₀ : Type u} [LieRing h₀] [LieAlgebra ℂ h₀]
  (T₀ : GKCoordinates (ℂ ⊗[ℝ] C) h₀) [T₀.Presentation] (j : h₀ →ₗ⁅ℂ⁆ h)
  (hi : j.comp T₀.inclusion = T.inclusion)
  (ha : (j.toLinearMap.rTensor (ℂ ⊗[ℝ] C)).comp T₀.adjoint.coact =
    T.adjoint.coact.comp j.toLinearMap)
  (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))

local notation "jProd" => (LieHom.id : g →ₗ⁅ℂ⁆ g).prodMap j

theorem restrictExteriorLie_inclusion
    (hi : j.comp T₀.inclusion = T.inclusion) :
    (jProd).comp (productPairCoordinates P T₀).inclusion = (PP).inclusion := by
  apply LieHom.ext
  intro D
  apply Prod.ext
  · rfl
  · let q := coordinateTangentMap (A := ℂ ⊗[ℝ] C)
      (B := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (productCoordinateInr A C) D
    change j (T₀.inclusion q) = T.inclusion q
    exact DFunLike.congr_fun hi q

theorem restrictExteriorLie_adjoint
    (ha : (j.toLinearMap.rTensor (ℂ ⊗[ℝ] C)).comp T₀.adjoint.coact =
      T.adjoint.coact.comp j.toLinearMap)
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C))) :
    ((jProd).toLinearMap.rTensor (ℂ ⊗[ℝ] (A ⊗[ℝ] C))).comp (productPairCoordinates P T₀).adjoint.coact =
      (PP).adjoint.coact.comp (jProd).toLinearMap := by
  apply colinear_of_algebraicPoints (c := (productPairCoordinates P T₀).adjoint)
    (d := (productPairCoordinates P T).adjoint) hAc (jProd).toLinearMap
  intro p x
  change (jProd) (atPoint p (productPairCoordinates P T₀).adjoint x) =
    atPoint p (productPairCoordinates P T).adjoint ((jProd) x)
  rw [product_adjoint_atPoint P T₀ p x,
    product_adjoint_atPoint P T p ((jProd) x)]
  apply Prod.ext
  · rfl
  · exact (atPoint_natural (p.comp (productCoordinateInr A C).toAlgHom)
      j.toLinearMap ha x.2).symm

/-- Restrict only the exterior Lie action of a product pair. -/
def restrictExteriorLie : Representations.{u} (PP) ⥤ Representations.{u} (productPairCoordinates P T₀) :=
  restrictLieFunctor (jProd) (restrictExteriorLie_inclusion T T₀ j hi)
    (restrictExteriorLie_adjoint T T₀ j ha hAc)

attribute [local implicit_reducible] restrictExteriorLie

section

set_option maxHeartbeats 235000

private theorem product_inner_restrict_point (M : Representations.{u} P) (N : Representations.{u} T)
    (p : (ℂ ⊗[ℝ] (A ⊗[ℝ] C)) →ₐ[ℂ] ℂ) (v : M.V) (w : N.V) :
    atPoint p (productPairTensor P T₀ hAc M ((restrictLieFunctor j hi ha).obj N)).coaction
      (v ⊗ₜ[ℂ] w) = atPoint p (productPairTensor P T hAc M N).coaction (v ⊗ₜ[ℂ] w) := by
  have hi' := productPairTensor_atPoint P T₀ hAc M ((restrictLieFunctor j hi ha).obj N) p v w
  have ho' := productPairTensor_atPoint P T hAc M N p v w
  let q := p.comp (productCoordinateInr A C).toAlgHom
  let a : M.V := atPoint (p.comp (productCoordinateInl A C).toAlgHom) M.coaction v
  have he := congrArg (fun b : N.V ↦ a ⊗ₜ[ℂ] b) (inflate_at_point j hi ha N q w)
  exact hi'.trans (he.trans ho'.symm)

private theorem restricted_product_point (M : Representations.{u} P) (N : Representations.{u} T)
    (p : (ℂ ⊗[ℝ] (A ⊗[ℝ] C)) →ₐ[ℂ] ℂ) (v : M.V ⊗[ℂ] N.V) :
    atPoint p (productPairTensor P T hAc M N).coaction v =
      atPoint p (productPairTensor P T₀ hAc M ((restrictLieFunctor j hi ha).obj N)).coaction v := by
  induction v using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | tmul v w => exact (product_inner_restrict_point T T₀ j hi ha hAc M N p v w).symm

private theorem restricted_product_action (M : Representations.{u} P) (N : Representations.{u} T)
    (x : g × h₀) :
    (productPairTensor P T hAc M N).action ((jProd) x) =
      (productPairTensor P T₀ hAc M ((restrictLieFunctor j hi ha).obj N)).action x := by
  apply TensorProduct.ext'
  intro v w
  exact (productPairTensor_action_tmul P T hAc M N ((jProd) x) v w).trans
    (productPairTensor_action_tmul P T₀ hAc M ((restrictLieFunctor j hi ha).obj N) x v w).symm

private def restrictExteriorLie_product_obj_iso (M : Representations.{u} P) (N : Representations.{u} T) :
    (restrictExteriorLie T T₀ j hi ha hAc).obj (productPairTensor P T hAc M N) ≅
      productPairTensor P T₀ hAc M ((restrictLieFunctor j hi ha).obj N) := by
  exact restrictLieIsoOfPoints (P := productPairCoordinates P T)
    (Q := productPairCoordinates P T₀) (jProd)
    (restrictExteriorLie_inclusion (P := P) T T₀ j hi)
    (restrictExteriorLie_adjoint (P := P) T T₀ j ha hAc)
    (productPairTensor P T hAc M N) (productPairTensor P T₀ hAc M ((restrictLieFunctor j hi ha).obj N))
    (LinearEquiv.refl ℂ (M.V ⊗[ℂ] N.V))
    (restricted_product_point T T₀ j hi ha hAc M N)
    (fun x ↦ LinearMap.congr_fun (restricted_product_action T T₀ j hi ha hAc M N x))

end

/-- Tensoring with an admissible exterior coefficient preserves injectives
after restriction to the full exterior compact pair. -/
theorem productPairTensorRight_restrictExteriorLie_preservesInjectiveObjects
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] C))
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] C))
    (integral : WithConv ((ℂ ⊗[ℝ] C) →ₗ[ℂ] ℂ))
    (hInt : CompactHecke.IsLeftIntegral integral) (hone : integral (1 : ℂ ⊗[ℝ] C) = 1)
    (hT₀ : Function.Surjective T₀.inclusion) (N : Representations.{u} T)
    (hN : HasFiniteMultiplicities N.coaction) :
    (productPairTensorRight P T hAc N ⋙ restrictExteriorLie T T₀ j hi ha hAc).PreservesInjectiveObjects := by
  constructor
  intro I hI
  letI : Injective I := hI
  have hInj := isInjective_of_categoricalInjective (I := I)
  have hN₀ : HasFiniteMultiplicities ((restrictLieFunctor j hi ha).obj N).coaction := by
    rw [restrictLieFunctor_coaction]
    exact hN
  have hProd := categoricalInjective (isInjective_productPairTensor_of_admissibleCompact
    T₀ hA hC hAc hred integral hInt hone hT₀ I hInj ((restrictLieFunctor j hi ha).obj N) hN₀)
  exact Injective.of_iso (restrictExteriorLie_product_obj_iso T T₀ j hi ha hAc I N).symm hProd


end RestrictExteriorLie

end ClassicalFPP.Representations
