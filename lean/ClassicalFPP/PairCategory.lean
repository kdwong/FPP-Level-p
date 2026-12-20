import ClassicalFPP.ZuckermanComplex
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace ClassicalFPP.PairModule

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair A g}

theorem intertwines_id (X : PairModule.{u} P) : X.Intertwines X LinearMap.id := by
  refine ⟨fun _ _ ↦ rfl, ?_⟩
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]

private def morphisms (X Y : PairModule.{u} P) : Submodule ℂ (X.V →ₗ[ℂ] Y.V) where
  carrier := {f | X.Intertwines Y f}
  zero_mem' := intertwines_zero X Y
  add_mem' := by
    intro f f' hf hf'
    change X.Intertwines Y f at hf
    change X.Intertwines Y f' at hf'
    refine ⟨fun z v ↦ ?_, ?_⟩
    · simp only [LinearMap.add_apply, map_add, hf.1, hf'.1]
    · change Y.coact.comp (f + f') = ((f + f').rTensor A).comp X.coact
      rw [LinearMap.comp_add, LinearMap.rTensor_add, LinearMap.add_comp, hf.2, hf'.2]
      rfl
  smul_mem' := by
    intro c f hf
    change X.Intertwines Y f at hf
    refine ⟨fun z v ↦ ?_, ?_⟩
    · simp only [LinearMap.smul_apply, map_smul, hf.1]
    · change Y.coact.comp (c • f) = ((c • f).rTensor A).comp X.coact
      rw [LinearMap.comp_smul, LinearMap.rTensor_smul, LinearMap.smul_comp, hf.2]
      rfl

/-- The category of algebraic pair modules and their equivariant linear maps. -/
instance : Category.{u} (PairModule.{u} P) where
  Hom X Y := morphisms X Y
  id X := ⟨LinearMap.id, intertwines_id X⟩
  comp f h := ⟨h.val.comp f.val, intertwines_comp h.property f.property⟩
  id_comp f := Subtype.ext (LinearMap.comp_id f.val)
  comp_id f := Subtype.ext (LinearMap.id_comp f.val)
  assoc f h k := Subtype.ext (LinearMap.comp_assoc f.val h.val k.val).symm

abbrev linearMap {X Y : PairModule.{u} P} (f : X ⟶ Y) : X.V →ₗ[ℂ] Y.V := f.val

abbrev ofMap {X Y : PairModule.{u} P} (f : X.V →ₗ[ℂ] Y.V) (hf : X.Intertwines Y f) : X ⟶ Y :=
  ⟨f, hf⟩

theorem morphism_intertwines {X Y : PairModule.{u} P} (f : X ⟶ Y) :
    X.Intertwines Y (linearMap f) := f.property

@[ext] theorem hom_ext {X Y : PairModule.{u} P} {f h : X ⟶ Y}
    (e : (linearMap f) = (linearMap h)) : f = h := Subtype.ext e

@[simp] theorem linearMap_id (X : PairModule.{u} P) : linearMap (𝟙 X : X ⟶ X) = LinearMap.id := rfl

@[simp] theorem linearMap_comp {X Y Z : PairModule.{u} P} (f : X ⟶ Y) (h : Y ⟶ Z) :
    linearMap (f ≫ h) = (linearMap h).comp (linearMap f) := rfl

instance : Preadditive (PairModule.{u} P) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(morphisms X Y))
  add_comp _ _ _ f f' h := hom_ext (LinearMap.comp_add (linearMap f) (linearMap f') (linearMap h))
  comp_add _ _ _ f h h' := hom_ext (LinearMap.add_comp (linearMap f) (linearMap h') (linearMap h))

instance : Linear ℂ (PairModule.{u} P) where
  homModule X Y := inferInstanceAs (Module ℂ ↥(morphisms X Y))
  smul_comp _ _ _ r f g := hom_ext (LinearMap.comp_smul (linearMap g) r (linearMap f))
  comp_smul _ _ _ f r g := hom_ext (LinearMap.smul_comp r (linearMap g) (linearMap f))

@[simp] theorem linearMap_smul {X Y : PairModule.{u} P} (r : ℂ) (f : X ⟶ Y) :
    linearMap (r • f) = r • linearMap f := rfl

@[simp] theorem linearMap_zero (X Y : PairModule.{u} P) :
    linearMap (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem linearMap_add {X Y : PairModule.{u} P} (f h : X ⟶ Y) :
    linearMap (f + h) = (linearMap f) + (linearMap h) := rfl

/-- The faithful additive functor taking the underlying complex vector space. -/
def forgetLinear : PairModule.{u} P ⥤ ModuleCat.{u} ℂ where
  obj X := X.V
  map f := ModuleCat.ofHom (linearMap f)

instance : (forgetLinear (P := P)).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

instance : (forgetLinear (P := P)).Additive where
  map_add := by intros; rfl

/-- Equivariance can be tested after an equivariant injective linear map. -/
theorem intertwines_of_injective_comp {X Y Z : PairModule.{u} P} {i : Y.V →ₗ[ℂ] Z.V}
    {f : X.V →ₗ[ℂ] Y.V} (hi : Y.Intertwines Z i) (hinj : Function.Injective i)
    (hf : X.Intertwines Z (i.comp f)) : X.Intertwines Y f := by
  refine ⟨fun a v ↦ hinj ((hf.1 a v).trans (hi.1 a (f v)).symm), ?_⟩
  apply LinearMap.ext
  intro v
  apply Module.Flat.rTensor_preserves_injective_linearMap i hinj
  have h₁ : Z.coact (i (f v)) = i.rTensor A (Y.coact (f v)) := LinearMap.congr_fun hi.2 (f v)
  have h₂ : Z.coact (i (f v)) = (i.comp f).rTensor A (X.coact v) := LinearMap.congr_fun hf.2 v
  change i.rTensor A (Y.coact (f v)) = i.rTensor A (f.rTensor A (X.coact v))
  rw [← h₁, h₂, LinearMap.rTensor_comp_apply]

/-- Equivariance can be tested after an equivariant surjective linear map. -/
theorem intertwines_of_comp_surjective {X Y Z : PairModule.{u} P} {p : X.V →ₗ[ℂ] Y.V}
    {f : Y.V →ₗ[ℂ] Z.V} (hp : X.Intertwines Y p) (hsurj : Function.Surjective p)
    (hf : X.Intertwines Z (f.comp p)) : Y.Intertwines Z f := by
  constructor
  · intro a w
    obtain ⟨v, rfl⟩ := hsurj w
    change f (Y.action a (p v)) = Z.action a (f (p v))
    rw [← hp.1 a v]
    exact hf.1 a v
  · apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := hsurj w
    have h₁ : Y.coact (p v) = p.rTensor A (X.coact v) := LinearMap.congr_fun hp.2 v
    have h₂ : Z.coact (f (p v)) = (f.comp p).rTensor A (X.coact v) := LinearMap.congr_fun hf.2 v
    change Z.coact (f (p v)) = f.rTensor A (Y.coact (p v))
    rw [h₁, h₂, LinearMap.rTensor_comp_apply]

/-- A bijective intertwiner is an isomorphism of pair modules. -/
def isoOfBijective {X Y : PairModule.{u} P} (f : X ⟶ Y)
    (hf : Function.Bijective (linearMap f)) : X ≅ Y := by
  let E := LinearEquiv.ofBijective (linearMap f) hf
  have hE : E.symm.toLinearMap.comp (linearMap f) = LinearMap.id :=
    LinearMap.ext E.symm_apply_apply
  have hE' : (linearMap f).comp E.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext E.apply_symm_apply
  refine ⟨f, ofMap E.symm.toLinearMap ?_, hom_ext hE, hom_ext hE'⟩
  exact intertwines_of_comp_surjective (morphism_intertwines f) hf.2 (hE ▸ intertwines_id X)

/-- An equivariant linear equivalence induces an isomorphism of pair modules. -/
def isoOfLinearEquiv {X Y : PairModule.{u} P} (f : X.V ≃ₗ[ℂ] Y.V)
    (hf : X.Intertwines Y f.toLinearMap) : X ≅ Y :=
  isoOfBijective (ofMap f.toLinearMap hf) f.bijective

end ClassicalFPP.PairModule

