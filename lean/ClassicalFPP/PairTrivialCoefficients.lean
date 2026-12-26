import ClassicalFPP.PairTensor
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  (P : PairCoordinates A g)

/-- A complex vector space with trivial Lie and compact actions. -/
abbrev trivialCoefficients (W : ModuleCat.{u} ℂ) : GKModule.{u} P where
  V := W
  action := 0
  coaction := TauCeti.Comodule.trivial
  compatible := by
    refine (PairCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro D
      apply LinearMap.ext
      intro w
      change 0 = LinearMap.tensorComponent (tangentFunctional A D) (w ⊗ₜ[ℂ] (1 : A))
      have h : tangentFunctional A D 1 = 0 := by
        change Coalgebra.counit (D.val 1) = 0
        simp
      rw [LinearMap.tensorComponent_tmul, h, zero_smul]
    · refine ⟨0, ?_⟩
      apply TensorProduct.ext'
      intro x w
      rfl

/-- The trivial coefficient module is functorial in its vector space. -/
def trivialCoefficientsFunctor : ModuleCat.{u} ℂ ⥤ GKModule.{u} P where
  obj := trivialCoefficients P
  map {W W'} f := ofMap f.hom ⟨by intro x w; simp, by
    apply LinearMap.ext
    intro w
    rfl⟩
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp] theorem trivialCoefficients_atPoint (p : A →ₐ[ℂ] ℂ) (W : ModuleCat.{u} ℂ) (w : W) :
    atPoint p (trivialCoefficients P W).coaction w = w := by
  change LinearMap.tensorComponent p.toLinearMap (w ⊗ₜ[ℂ] (1 : A)) = w
  simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]

variable (hA : AlgebraicPointsSeparate A)

/-- A vector of a trivial coefficient space gives an equivariant insertion into the tensor. -/
def trivialCoefficientTensorInsertion (T : GKModule.{u} P) (W : ModuleCat.{u} ℂ) (w : W) :
    T ⟶ tensorProduct (trivialCoefficients P W) T hA := by
  refine ofMap (TensorProduct.mk ℂ W T.V w) ⟨?_, ?_⟩
  ·
    intro x t
    change w ⊗ₜ[ℂ] T.action x t =
      (tensorProduct (trivialCoefficients P W) T hA).action x (w ⊗ₜ[ℂ] t)
    rw [tensorProduct_action_tmul]
    change _ = 0 ⊗ₜ[ℂ] t + w ⊗ₜ[ℂ] T.action x t
    rw [TensorProduct.zero_tmul, zero_add]
  ·
    symm
    apply colinear_of_algebraicPoints hA
    intro p t
    change w ⊗ₜ[ℂ] atPoint p T.coaction t =
      atPoint p (tensorProduct (trivialCoefficients P W) T hA).coaction (w ⊗ₜ[ℂ] t)
    rw [atPoint_tensor p (trivialCoefficients P W).coaction T.coaction, trivialCoefficients_atPoint]

@[simp] theorem trivialCoefficientTensorInsertion_apply
    (T : GKModule.{u} P) (W : ModuleCat.{u} ℂ) (w : W) (t : T.V) :
    linearMap (trivialCoefficientTensorInsertion P hA T W w) t = w ⊗ₜ[ℂ] t := rfl

end ClassicalFPP.GKModule
