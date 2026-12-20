import ClassicalFPP.PairKernels
import ClassicalFPP.RationalComoduleProduct
import Mathlib.Algebra.Module.PUnit
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace ClassicalFPP.PairModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair A g} (X Y : PairModule.{u} P)

private def productAction : g →ₗ⁅ℂ⁆ Module.End ℂ (X.V × Y.V) where
  toFun a := (X.action a).prodMap (Y.action a)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (LinearMap.congr_fun (map_add X.action a b) x.1)
      (LinearMap.congr_fun (map_add Y.action a b) x.2)
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (LinearMap.congr_fun (map_smul X.action c a) x.1)
      (LinearMap.congr_fun (map_smul Y.action c a) x.2)
  map_lie' {a b} := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (LinearMap.congr_fun (X.action.map_lie a b) x.1)
      (LinearMap.congr_fun (Y.action.map_lie a b) x.2)

local notation "ρprod" => RationalComodule.product X.coaction Y.coaction
local notation "ι₁" => RationalComodule.productFst X.coaction Y.coaction
local notation "ι₂" => RationalComodule.productSnd X.coaction Y.coaction

/-- The direct product of two representations of the same pair. -/
def productPair : PairModule.{u} P where
  V := ModuleCat.of ℂ (X.V × Y.V)
  action := productAction X Y
  coaction := ρprod
  differential := by
    let _ := X.coaction
    let _ := Y.coaction
    let _ := ρprod
    intro D
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · change X.action (P.inclusion D) v.1 = _
      rw [X.differential]
      exact RationalComodule.differential_natural D ι₁ v
    · change Y.action (P.inclusion D) v.2 = _
      rw [Y.differential]
      exact RationalComodule.differential_natural D ι₂ v
  covariance := by
    let _ := P.adjoint
    let _ := X.coaction
    let _ := Y.coaction
    let _ := ρprod
    let _ := TauCeti.Comodule.tensor ℂ A g X.V
    let _ := TauCeti.Comodule.tensor ℂ A g Y.V
    let _ := TauCeti.Comodule.tensor ℂ A g (X.V × Y.V)
    obtain ⟨f, hf⟩ := X.covariance
    obtain ⟨h, hh⟩ := Y.covariance
    let i := TauCeti.Comodule.Hom.id ℂ A g
    refine ⟨RationalComodule.productLift X.coaction Y.coaction
      (f.comp (TauCeti.Comodule.Hom.tensorMap i ι₁))
      (h.comp (TauCeti.Comodule.Hom.tensorMap i ι₂)), ?_⟩
    apply TensorProduct.ext'
    intro a v
    change (f.toLinearMap (a ⊗ₜ[ℂ] v.1), h.toLinearMap (a ⊗ₜ[ℂ] v.2)) = productAction X Y a v
    rw [hf, hh]
    rfl

abbrev productFst : productPair X Y ⟶ X := by
  let _ := X.coaction
  let _ := ρprod
  exact ofMap (ι₁).toLinearMap ⟨fun _ _ ↦ rfl, (ι₁).map_coact.symm⟩

abbrev productSnd : productPair X Y ⟶ Y := by
  let _ := Y.coaction
  let _ := ρprod
  exact ofMap (ι₂).toLinearMap ⟨fun _ _ ↦ rfl, (ι₂).map_coact.symm⟩

def productLift {W : PairModule.{u} P} (f : W ⟶ X) (h : W ⟶ Y) : W ⟶ productPair X Y := by
  let _ := W.coaction
  let _ := X.coaction
  let _ := Y.coaction
  let _ := ρprod
  let F := RationalComodule.productLift X.coaction Y.coaction
    (toComoduleHom (morphism_intertwines f)) (toComoduleHom (morphism_intertwines h))
  refine ofMap F.toLinearMap ⟨fun a v ↦ ?_, F.map_coact.symm⟩
  exact Prod.ext ((morphism_intertwines f).1 a v) ((morphism_intertwines h).1 a v)

private def productPair_isLimit :
    IsLimit (BinaryFan.mk (productFst X Y) (productSnd X Y)) :=
  BinaryFan.isLimitMk (fun s ↦ productLift X Y s.fst s.snd)
    (fun _ ↦ hom_ext rfl) (fun _ ↦ hom_ext rfl) fun s m hf hh ↦ by
      apply hom_ext
      apply LinearMap.ext
      intro v
      exact Prod.ext (LinearMap.congr_fun (congrArg linearMap hf) v)
        (LinearMap.congr_fun (congrArg linearMap hh) v)

instance : HasBinaryProducts (PairModule.{u} P) :=
  letI : ∀ {X Y : PairModule.{u} P}, HasLimit (pair X Y) :=
    fun {X Y} ↦ ⟨⟨_, productPair_isLimit X Y⟩⟩
  hasBinaryProducts_of_hasLimit_pair (PairModule.{u} P)

private def zeroPair : PairModule.{u} P where
  V := ModuleCat.of ℂ PUnit.{u + 1}
  action := 0
  coaction := TauCeti.Comodule.trivial (R := ℂ) (C := A) (M := PUnit.{u + 1})
  differential := by
    intro D
    apply LinearMap.ext
    intro v
    exact Subsingleton.elim _ _
  covariance := by
    let _ := P.adjoint
    let _ := TauCeti.Comodule.trivial (R := ℂ) (C := A) (M := PUnit.{u + 1})
    let _ := TauCeti.Comodule.tensor ℂ A g PUnit.{u + 1}
    exact ⟨0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩

instance : HasZeroObject (PairModule.{u} P) where
  zero := ⟨zeroPair (P := P), by
    rw [IsZero.iff_id_eq_zero]
    apply hom_ext
    apply LinearMap.ext
    intro v
    change v = (0 : PUnit.{u + 1})
    exact @Subsingleton.elim PUnit.{u + 1} inferInstance v 0⟩

/-- The category of algebraic pair modules is abelian. -/
instance instAbelian : Abelian (PairModule.{u} P) where
  has_finite_products := hasFiniteProducts_of_has_binary_and_terminal

end ClassicalFPP.PairModule

