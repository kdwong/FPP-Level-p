import ClassicalFPP.CanonicalProductPair
import ClassicalFPP.PairRationalTensor
import ClassicalFPP.PairTensor
import ClassicalFPP.ProductRationalCompactIsomorphisms
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionThreeRealization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! External tensor products for the canonical product of two algebraic pairs. -/

noncomputable section

open CategoryTheory LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option Elab.async false

namespace ClassicalFPP

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : AlgebraicPair (ℂ ⊗[ℝ] A) g) (Q : AlgebraicPair (ℂ ⊗[ℝ] B) h)

local notation "Cprod" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "R" => productAlgebraicPair P Q
local notation "i" => productCoordinateInl A B
local notation "j" => productCoordinateInr A B

private theorem evaluated_product
    {D V W : Type*} [CommRing D] [Bialgebra ℂ D]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ D V) (d : TauCeti.Comodule ℂ D W)
    (k : D →ₐ[ℂ] ℂ) (z : V × W) :
    atPoint k (product c d) z = (atPoint k c z.1, atPoint k d z.2) := by
  let _ := c
  let _ := d
  let _ := product c d
  apply Prod.ext
  · exact (atPoint_natural k (productFst c d).toLinearMap (productFst c d).map_coact z).symm
  · exact (atPoint_natural k (productSnd c d).toLinearMap (productSnd c d).map_coact z).symm

/-- The adjoint action of a product point acts componentwise. -/
theorem product_adjoint_atPoint (k : Cprod →ₐ[ℂ] ℂ) (z : g × h) :
    atPoint (B := Cprod) k (R).adjoint z =
      (atPoint (B := ℂ ⊗[ℝ] A) (k.comp (i).toAlgHom) P.adjoint z.1,
        atPoint (B := ℂ ⊗[ℝ] B) (k.comp (j).toAlgHom) Q.adjoint z.2) := by
  let c : TauCeti.Comodule ℂ Cprod g :=
    corestrictRationalComodule (C := ℂ ⊗[ℝ] A) (D := Cprod) (i).toCoalgHom P.adjoint
  let d : TauCeti.Comodule ℂ Cprod h :=
    corestrictRationalComodule (C := ℂ ⊗[ℝ] B) (D := Cprod) (j).toCoalgHom Q.adjoint
  have hl := SectionFour.pairCoordinate_corestrict_atPoint
    (B := ℂ ⊗[ℝ] A) (C := Cprod) (i) P.adjoint k z.1
  have hr := SectionFour.pairCoordinate_corestrict_atPoint
    (B := ℂ ⊗[ℝ] B) (C := Cprod) (j) Q.adjoint k z.2
  change atPoint (B := Cprod) k (product (A := Cprod) c d) z = _
  rw [evaluated_product (D := Cprod) c d k z]
  exact Prod.ext hl hr



@[instance_reducible] private def firstProductModule (hSep : AlgebraicPointsSeparate Cprod) (M : PairModule.{u} P) :
    PairModule.{u} (R) := by
  let f : g × h →ₗ⁅ℂ⁆ g := LieHom.fst ℂ g h
  have hi (D : AlgebraicGroupLieAlgebra ℂ Cprod) :
      f ((R).inclusion D) =
        P.inclusion (coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := Cprod) (i) D) := rfl
  have ha (k : Cprod →ₐ[ℂ] ℂ) (z : g × h) :
      f (atPoint (B := Cprod) k (R).adjoint z) =
        atPoint (B := ℂ ⊗[ℝ] A) (k.comp (i).toAlgHom) P.adjoint (f z) :=
    congrArg Prod.fst (product_adjoint_atPoint P Q k z)
  exact @SectionFour.pairCoordinateTransport (ℂ ⊗[ℝ] A) Cprod g (g × h)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance P (R) (i) f hi ha hSep M

@[instance_reducible] private def secondProductModule (hSep : AlgebraicPointsSeparate Cprod) (M : PairModule.{u} Q) :
    PairModule.{u} (R) := by
  let f : g × h →ₗ⁅ℂ⁆ h := LieHom.snd ℂ g h
  have hi (D : AlgebraicGroupLieAlgebra ℂ Cprod) :
      f ((R).inclusion D) =
        Q.inclusion (coordinateTangentMap (A := ℂ ⊗[ℝ] B) (B := Cprod) (j) D) := rfl
  have ha (k : Cprod →ₐ[ℂ] ℂ) (z : g × h) :
      f (atPoint (B := Cprod) k (R).adjoint z) =
        atPoint (B := ℂ ⊗[ℝ] B) (k.comp (j).toAlgHom) Q.adjoint (f z) :=
    congrArg Prod.snd (product_adjoint_atPoint P Q k z)
  exact @SectionFour.pairCoordinateTransport (ℂ ⊗[ℝ] B) Cprod h (g × h)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance Q (R) (j) f hi ha hSep M

/-- The external tensor product with the actual product compact
coaction and the action by the two Lie algebra factors. -/
@[instance_reducible] def productPairTensor (hSep : AlgebraicPointsSeparate Cprod)
    (M : PairModule.{u} P) (N : PairModule.{u} Q) : PairModule.{u} (R) :=
  PairModule.rationalTensorProduct (A := Cprod) (g := g × h) (P := R)
    (firstProductModule P Q hSep M) (secondProductModule P Q hSep N)

theorem productPairTensor_action_tmul (hC : AlgebraicPointsSeparate Cprod)
    (X : PairModule.{u} P) (Y : PairModule.{u} Q) (x : g × h) (v : X.V) (w : Y.V) :
    (productPairTensor P Q hC X Y).action x (v ⊗ₜ[ℂ] w) =
      X.action x.1 v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.action x.2 w := rfl

theorem productPairTensor_atPoint (hC : AlgebraicPointsSeparate Cprod)
    (X : PairModule.{u} P) (Y : PairModule.{u} Q) (k : Cprod →ₐ[ℂ] ℂ) (v : X.V) (w : Y.V) :
    atPoint (B := Cprod) k (productPairTensor P Q hC X Y).coaction (v ⊗ₜ[ℂ] w) =
      atPoint (B := ℂ ⊗[ℝ] A) (k.comp (i).toAlgHom) X.coaction v ⊗ₜ[ℂ]
        atPoint (B := ℂ ⊗[ℝ] B) (k.comp (j).toAlgHom) Y.coaction w := by
  exact productRationalTensor_atPoint (A₁ := A) (A₂ := B) X.coaction Y.coaction k v w

/-- The underlying vector space of the product pair tensor is the ordinary tensor product. -/
def productPairTensorLinearEquiv (hC : AlgebraicPointsSeparate Cprod)
    (X : PairModule.{u} P) (Y : PairModule.{u} Q) :
    X.V ⊗[ℂ] Y.V ≃ₗ[ℂ] (productPairTensor P Q hC X Y).V := by
  change X.V ⊗[ℂ] Y.V ≃ₗ[ℂ] X.V ⊗[ℂ] Y.V
  exact LinearEquiv.refl ℂ _

/-- The tensor product of two morphisms of algebraic pair modules,
with the canonical product compact coaction. -/
def productPairTensorMap (hC : AlgebraicPointsSeparate Cprod)
    {X X' : PairModule.{u} P} {Y Y' : PairModule.{u} Q}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    productPairTensor P Q hC X Y ⟶ productPairTensor P Q hC X' Y' := by
  let F := PairModule.linearMap f
  let G := PairModule.linearMap g
  let T := TensorProduct.map F G
  have hf := PairModule.morphism_intertwines f
  have hg := PairModule.morphism_intertwines g
  refine PairModule.ofMap T ⟨?_, ?_⟩
  · intro x
    have he : T.comp ((productPairTensor P Q hC X Y).action x) =
        ((productPairTensor P Q hC X' Y').action x).comp T := by
      apply TensorProduct.ext'
      intro v w
      change X.V at v
      change Y.V at w
      change T ((productPairTensor P Q hC X Y).action x (v ⊗ₜ[ℂ] w)) =
        (productPairTensor P Q hC X' Y').action x (T (v ⊗ₜ[ℂ] w))
      simp only [productPairTensor_action_tmul, T, map_add,
        TensorProduct.map_tmul, F, G]
      rw [productPairTensor_action_tmul P Q hC X' Y' x]
      have hf' : F (X.action x.1 v) = X'.action x.1 (F v) := hf.1 x.1 v
      have hg' : G (Y.action x.2 w) = Y'.action x.2 (G w) := hg.1 x.2 w
      rw [hf', hg']
    exact LinearMap.congr_fun he
  · symm
    change T.rTensor Cprod ∘ₗ (productPairTensor P Q hC X Y).coact =
      (productPairTensor P Q hC X' Y').coact ∘ₗ T
    refine colinear_of_algebraicPoints hC
      (c := (productPairTensor P Q hC X Y).coaction)
      (d := (productPairTensor P Q hC X' Y').coaction) T ?_
    intro k
    have he : T.comp (atPoint k (productPairTensor P Q hC X Y).coaction) =
        (atPoint k (productPairTensor P Q hC X' Y').coaction).comp T := by
      apply TensorProduct.ext'
      intro v w
      change X.V at v
      change Y.V at w
      change T (atPoint k (productPairTensor P Q hC X Y).coaction (v ⊗ₜ[ℂ] w)) =
        atPoint k (productPairTensor P Q hC X' Y').coaction (T (v ⊗ₜ[ℂ] w))
      simp only [productPairTensor_atPoint, T, TensorProduct.map_tmul, F, G]
      rw [productPairTensor_atPoint P Q hC X' Y' k]
      rw [atPoint_natural _ _ hf.2.symm, atPoint_natural _ _ hg.2.symm]
    exact LinearMap.congr_fun he

/-- External tensor product of two equivariant isomorphisms. -/
def productPairTensorIso (hC : AlgebraicPointsSeparate Cprod)
    {X X' : PairModule.{u} P} {Y Y' : PairModule.{u} Q} (a : X ≅ X') (b : Y ≅ Y') :
    productPairTensor P Q hC X Y ≅ productPairTensor P Q hC X' Y' where
  hom := productPairTensorMap P Q hC a.hom b.hom
  inv := productPairTensorMap P Q hC a.inv b.inv
  hom_inv_id := PairModule.hom_ext (TensorProduct.ext' fun v w ↦ by
    have ha := LinearMap.congr_fun (congrArg PairModule.linearMap a.hom_inv_id) v
    have hb := LinearMap.congr_fun (congrArg PairModule.linearMap b.hom_inv_id) w
    simp only [PairModule.linearMap_comp, LinearMap.comp_apply, PairModule.linearMap_id,
      LinearMap.id_apply] at ha hb
    change PairModule.linearMap a.inv (PairModule.linearMap a.hom v) ⊗ₜ[ℂ]
      PairModule.linearMap b.inv (PairModule.linearMap b.hom w) = v ⊗ₜ[ℂ] w
    rw [ha, hb])
  inv_hom_id := PairModule.hom_ext (TensorProduct.ext' fun v w ↦ by
    have ha := LinearMap.congr_fun (congrArg PairModule.linearMap a.inv_hom_id) v
    have hb := LinearMap.congr_fun (congrArg PairModule.linearMap b.inv_hom_id) w
    simp only [PairModule.linearMap_comp, LinearMap.comp_apply, PairModule.linearMap_id,
      LinearMap.id_apply] at ha hb
    change PairModule.linearMap a.hom (PairModule.linearMap a.inv v) ⊗ₜ[ℂ]
      PairModule.linearMap b.hom (PairModule.linearMap b.inv w) = v ⊗ₜ[ℂ] w
    rw [ha, hb])

/-- Tensoring the two specified subquotients gives a subquotient for
the canonical product pair. The inclusion and quotient are the
external products of the original maps. -/
theorem productPairTensor_isPairSubquotient (hC : AlgebraicPointsSeparate Cprod)
    {X X' : PairModule.{u} P} {Y Y' : PairModule.{u} Q}
    (hX : SectionThree.IsPairSubquotient X X') (hY : SectionThree.IsPairSubquotient Y Y') :
    SectionThree.IsPairSubquotient (productPairTensor P Q hC X Y)
      (productPairTensor P Q hC X' Y') := by
  obtain ⟨M, iM, qM, hiM, hqM⟩ := hX
  obtain ⟨N, iN, qN, hiN, hqN⟩ := hY
  refine ⟨productPairTensor P Q hC M N, productPairTensorMap P Q hC iM iN,
    productPairTensorMap P Q hC qM qN, ?_, ?_⟩
  · change Function.Injective (TensorProduct.map (PairModule.linearMap iM) (PairModule.linearMap iN))
    exact TensorProduct.map_injective_of_flat_flat _ _ hiM hiN
  · change Function.Surjective (TensorProduct.map (PairModule.linearMap qM) (PairModule.linearMap qN))
    exact TensorProduct.map_surjective hqM hqN

/-- Adjoining a fixed second factor by external tensor product. -/
def productPairTensorRight (hC : AlgebraicPointsSeparate Cprod)
    (Y : PairModule.{u} Q) : PairModule.{u} P ⥤ PairModule.{u} (R) where
  obj X := productPairTensor P Q hC X Y
  map f := productPairTensorMap P Q hC f (𝟙 Y)
  map_id X := by
    apply PairModule.hom_ext
    change TensorProduct.map (PairModule.linearMap (𝟙 X)) (PairModule.linearMap (𝟙 Y)) =
      PairModule.linearMap (𝟙 (productPairTensor P Q hC X Y))
    simp only [PairModule.linearMap_id, TensorProduct.map_id]
  map_comp f g := by
    apply PairModule.hom_ext
    apply TensorProduct.ext'
    intro v w
    change TensorProduct.map (PairModule.linearMap (f ≫ g)) (PairModule.linearMap (𝟙 Y))
        (v ⊗ₜ[ℂ] w) =
      TensorProduct.map (PairModule.linearMap g) (PairModule.linearMap (𝟙 Y))
        (TensorProduct.map (PairModule.linearMap f) (PairModule.linearMap (𝟙 Y)) (v ⊗ₜ[ℂ] w))
    simp only [TensorProduct.map_tmul, PairModule.linearMap_comp, PairModule.linearMap_id,
      LinearMap.comp_apply, LinearMap.id_apply]

instance productPairTensorRight_preservesMonomorphisms (hC : AlgebraicPointsSeparate Cprod)
    (Y : PairModule.{u} Q) : (productPairTensorRight P Q hC Y).PreservesMonomorphisms where
  preserves f _ := by
    apply PairModule.mono_of_injective
    change Function.Injective
      (TensorProduct.map (PairModule.linearMap f) (PairModule.linearMap (𝟙 Y)))
    rw [PairModule.linearMap_id]
    exact TensorProduct.map_injective_of_flat_flat _ _ (PairModule.injective_of_mono f)
      Function.injective_id

instance productPairTensorRight_additive (hC : AlgebraicPointsSeparate Cprod)
    (Y : PairModule.{u} Q) : (productPairTensorRight P Q hC Y).Additive where
  map_add := by
    intro X Z f g
    apply PairModule.hom_ext
    apply TensorProduct.ext'
    intro v w
    change TensorProduct.map (PairModule.linearMap (f + g)) (LinearMap.id : Y.V →ₗ[ℂ] Y.V)
        (v ⊗ₜ[ℂ] w) =
      TensorProduct.map (PairModule.linearMap f) LinearMap.id (v ⊗ₜ[ℂ] w) +
        TensorProduct.map (PairModule.linearMap g) LinearMap.id (v ⊗ₜ[ℂ] w)
    simp only [TensorProduct.map_tmul, PairModule.linearMap_add, LinearMap.add_apply,
      TensorProduct.add_tmul]
    rfl

/-- External tensor product with a fixed module is exact over the
complex field, with the same underlying maps as the ordinary tensor
product of vector spaces. -/
instance productPairTensorRight_preservesHomology (hC : AlgebraicPointsSeparate Cprod)
    (Y : PairModule.{u} Q) : (productPairTensorRight P Q hC Y).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (by
    intro T h
    apply PairModule.shortComplex_exact_of_range
    have he := LinearMap.exact_iff.mpr ((PairModule.shortComplex_exact_iff_range T).mp h).symm
    change LinearMap.range ((PairModule.linearMap T.f).rTensor Y.V) =
      LinearMap.ker ((PairModule.linearMap T.g).rTensor Y.V)
    exact (Module.Flat.rTensor_exact (M := Y.V) he).linearMap_ker_eq.symm)

/-- Transport the product of two specified subquotients to the pair of
the normalized induction in stages. The isomorphisms specify both the
constituent and the entire induced representation. -/
theorem productPairTensor_isPairSubquotient_of_equiv
    {D b : Type u} [CommRing D] [Bialgebra ℂ D] [LieRing b] [LieAlgebra ℂ b]
    {P' : AlgebraicPair D b} (hC : AlgebraicPointsSeparate Cprod)
    (E : PairModule.{u} (R) ≌ PairModule.{u} P')
    {X X' : PairModule.{u} P} {Y Y' : PairModule.{u} Q}
    {V W : PairModule.{u} P'}
    (eV : E.functor.obj (productPairTensor P Q hC X Y) ≅ V)
    (eW : E.functor.obj (productPairTensor P Q hC X' Y') ≅ W)
    (hX : SectionThree.IsPairSubquotient X X') (hY : SectionThree.IsPairSubquotient Y Y') :
    SectionThree.IsPairSubquotient V W := by
  obtain ⟨M, iM, qM, hiM, hqM⟩ := productPairTensor_isPairSubquotient P Q hC hX hY
  letI : Mono iM := PairModule.mono_of_injective iM hiM
  letI : Epi qM := PairModule.epi_of_surjective qM hqM
  exact ⟨E.functor.obj M, E.functor.map iM ≫ eW.hom, E.functor.map qM ≫ eV.hom,
    PairModule.injective_of_mono _, PairModule.surjective_of_epi _⟩

end ClassicalFPP
