import ClassicalFPP.SectionFiveQuaternionicMovingTensorSourceRational
import ClassicalFPP.CartanNoncompactNeighbor

/-! The constructed detecting type is a neighbour in the literal original tensor product. -/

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

/-- Transport the detected block coefficient through the specified rational
source equivalence. The resulting original compact intertwiner proves both
actual nonzero moving evaluation and the native neighbour assertion. -/
theorem quaternionicMovingTensorSource_constructs_neighbor
    (D : CompactWeightData P) (e : U ≃ₗ[ℂ] V)
    (he : ∀ (k : Coord →ₐ[ℂ] ℂ) (u : U),
      e (atPoint (B := Coord) k δ.action u) =
        atPoint (B := CoordSmall) (k.comp (productCoordinateInr A₁ A₂).toAlgHom) η.action (e u))
    {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (I : Finset (Fin s)) (f : U →ₗ[ℂ] Z)
    (θ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) :
    letI := θ.action
    ∀ (G : Hom ℂ Coord (Fin θ.dim → ℂ) (E₁ ⊗[ℂ] (V ⊗[ℂ] E₂))),
      (quaternionicMovingTensorEvaluation s m I (f.comp e.symm.toLinearMap)).comp G.toLinearMap ≠ 0 →
      ∃ H : Hom ℂ Coord (Fin θ.dim → ℂ) (U ⊗[ℂ] (P).p),
        D.IsNeighbor δ θ ∧ (quaternionicOriginalMovingEvaluation s m I f).comp H.toLinearMap ≠ 0 := by
  letI := θ.action
  intro G hn
  let H := (quaternionicMovingTensorSourceHom s m δ η e he).comp G
  have heq : (quaternionicOriginalMovingEvaluation s m I f).comp H.toLinearMap =
      (quaternionicMovingTensorEvaluation s m I (f.comp e.symm.toLinearMap)).comp G.toLinearMap := by
    change ((quaternionicOriginalMovingEvaluation s m I f).comp
      (quaternionicMovingTensorSourceEquiv s m e).toLinearMap).comp G.toLinearMap = _
    rw [quaternionicOriginalMovingEvaluation_comp_source]
  have hne : (quaternionicOriginalMovingEvaluation s m I f).comp H.toLinearMap ≠ 0 := by
    rw [heq]
    exact hn
  have hH : H.toLinearMap ≠ 0 := by
    intro hz
    exact hne (by rw [hz, LinearMap.comp_zero])
  exact ⟨H, D.isNeighbor_of_noncompactAdjoint_occurs
    (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s) δ θ ⟨H, hH⟩, hne⟩

end ClassicalFPP.SectionFive
