import ClassicalFPP.SectionFiveQuaternionicMovingTensorSource
import ClassicalFPP.SectionFiveQuaternionicNoncompactRationalHom

/-! Rational equivariance of the exact original moving tensor source identification. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
set_option Elab.async false

namespace ClassicalFPP.SectionFive
variable (s m : ℕ)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "A₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "A₂" => quaternionicCompactCoordinateAlgebra s
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "CoordSmall" => ℂ ⊗[ℝ] A₂
private local instance sourceCoordinateCommRing : CommRing Coord := inferInstance
private local instance sourceCoordinateAlgebra : Algebra ℂ Coord := inferInstance
private local instance sourceCoordinateModule : Module ℂ Coord := Algebra.toModule
private local instance sourceCoordinateHopf : HopfAlgebra ℂ Coord := inferInstance
private local instance smallCoordinateCommRing : CommRing CoordSmall := inferInstance
private local instance smallCoordinateAlgebra : Algebra ℂ CoordSmall := inferInstance
private local instance smallCoordinateModule : Module ℂ CoordSmall := Algebra.toModule
private local instance smallCoordinateHopf : HopfAlgebra ℂ CoordSmall := inferInstance
local notation "E₁" => (Fin (s + m) ⊕ Fin (s + m) → ℂ)
local notation "E₂" => (Fin s ⊕ Fin s → ℂ)
private local instance realKilling : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance complexKilling : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  isKilling_complexification
variable (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
  (η : CompactType (quaternionicCompactCoordinateAlgebra s))
local notation "U" => (Fin δ.dim → ℂ)
local notation "V" => (Fin η.dim → ℂ)
private local instance sourceComodule : TauCeti.Comodule ℂ Coord U := δ.action
private local instance factorComodule : TauCeti.Comodule ℂ CoordSmall V := η.action
private local instance largeDefiningComodule : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₁) E₁ := quaternionicCompactBlockDefining (s + m)
private local instance smallDefiningComodule : TauCeti.Comodule ℂ CoordSmall E₂ := quaternionicCompactBlockDefining s
private local instance smallTensorComodule : TauCeti.Comodule ℂ CoordSmall (V ⊗[ℂ] E₂) := TauCeti.Comodule.tensor ℂ CoordSmall V E₂
local notation "Csrc" => productRationalTensor (quaternionicCompactBlockDefining (s + m))
  (TauCeti.Comodule.tensor ℂ CoordSmall V E₂)
set_option quotPrecheck false in
local notation "Cp" => (P).noncompactAdjointComodule (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
private local instance blockSourceComodule : TauCeti.Comodule ℂ Coord (E₁ ⊗[ℂ] (V ⊗[ℂ] E₂)) := Csrc
private local instance noncompactComodule : TauCeti.Comodule ℂ Coord (P).p := Cp
set_option quotPrecheck false in
local notation "Cdst" => TauCeti.Comodule.tensor ℂ Coord U (P).p
private local instance originalTensorComodule : TauCeti.Comodule ℂ Coord (U ⊗[ℂ] (P).p) := Cdst

attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra

/-- The canonical original tensor source equivalence intertwines every
original complex compact point. The factor identity is the one constructed
from the original compact type, and the noncompact equivalence is unchanged. -/
theorem quaternionicMovingTensorSourceEquiv_atPoint
    (e : U ≃ₗ[ℂ] V)
    (he : ∀ (k : Coord →ₐ[ℂ] ℂ) (u : U),
      e (atPoint (B := Coord) k δ.action u) =
        atPoint (B := CoordSmall) (k.comp (productCoordinateInr A₁ A₂).toAlgHom) η.action (e u))
    (k : Coord →ₐ[ℂ] ℂ) (w : E₁ ⊗[ℂ] (V ⊗[ℂ] E₂)) :
    quaternionicMovingTensorSourceEquiv s m e (atPoint (B := Coord) k Csrc w) =
      atPoint (B := Coord) k Cdst (quaternionicMovingTensorSourceEquiv s m e w) := by
  have hi (v : V) : e.symm
      (atPoint (B := CoordSmall) (k.comp (productCoordinateInr A₁ A₂).toAlgHom) η.action v) =
      atPoint (B := Coord) k δ.action (e.symm v) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  induction w using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero, LinearEquiv.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add, LinearEquiv.map_add, hx, hy]
  | tmul a z =>
    induction z using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, LinearMap.map_zero, LinearEquiv.map_zero]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, LinearMap.map_add, LinearEquiv.map_add, hx, hy]
    | tmul v b =>
      have hs := productRationalTensor_atPoint (quaternionicCompactBlockDefining (s + m))
        (TauCeti.Comodule.tensor ℂ CoordSmall V E₂) k a (v ⊗ₜ[ℂ] b)
      have hv := atPoint_tensor (B := CoordSmall) (k.comp (productCoordinateInr A₁ A₂).toAlgHom)
        η.action (quaternionicCompactBlockDefining s) v b
      have ht := atPoint_tensor (B := Coord) k δ.action (Cp) (e.symm v)
        (originalQuaternionicNoncompactTensorEquiv (s + m) s (a ⊗ₜ[ℂ] b))
      have hn := originalQuaternionicNoncompactTensorEquiv_atPoint (s + m) s
        (WithConv.toConv k) (a ⊗ₜ[ℂ] b)
      dsimp only at hn
      have hprod := productRationalTensor_atPoint
        (quaternionicCompactBlockDefining (s + m)) (quaternionicCompactBlockDefining s) k a b
      have hn' := (congrArg (originalQuaternionicNoncompactTensorEquiv (s + m) s) hprod).symm.trans hn
      have hsrc := hs.trans (congrArg
        (fun z ↦ atPoint (k.comp (productCoordinateInl A₁ A₂).toAlgHom)
          (quaternionicCompactBlockDefining (s + m)) a ⊗ₜ[ℂ] z) hv)
      exact (congrArg (quaternionicMovingTensorSourceEquiv s m e) hsrc).trans
        ((quaternionicMovingTensorSourceEquiv_tmul s m e _ _ _).trans
          ((congrArg₂ (fun x y ↦ x ⊗ₜ[ℂ] y) (hi v) hn').trans
            (ht.symm.trans (congrArg (atPoint (B := Coord) k Cdst)
              (quaternionicMovingTensorSourceEquiv_tmul s m e a v b).symm))))

/-- The same canonical source equivalence as an actual rational compact morphism. -/
def quaternionicMovingTensorSourceHom
    (e : U ≃ₗ[ℂ] V)
    (he : ∀ (k : Coord →ₐ[ℂ] ℂ) (u : U),
      e (atPoint (B := Coord) k δ.action u) =
        atPoint (B := CoordSmall) (k.comp (productCoordinateInr A₁ A₂).toAlgHom) η.action (e u)) :
    Hom ℂ Coord (E₁ ⊗[ℂ] (V ⊗[ℂ] E₂)) (U ⊗[ℂ] (P).p) := by
  refine ⟨(quaternionicMovingTensorSourceEquiv s m e).toLinearMap, ?_⟩
  apply colinear_of_algebraicPoints (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
  intro k w
  exact quaternionicMovingTensorSourceEquiv_atPoint s m δ η e he k w

theorem quaternionicMovingTensorSourceHom_bijective
    (e : U ≃ₗ[ℂ] V)
    (he : ∀ (k : Coord →ₐ[ℂ] ℂ) (u : U),
      e (atPoint (B := Coord) k δ.action u) =
        atPoint (B := CoordSmall) (k.comp (productCoordinateInr A₁ A₂).toAlgHom) η.action (e u)) :
    Function.Bijective (quaternionicMovingTensorSourceHom s m δ η e he).toLinearMap :=
  (quaternionicMovingTensorSourceEquiv s m e).bijective

end ClassicalFPP.SectionFive
