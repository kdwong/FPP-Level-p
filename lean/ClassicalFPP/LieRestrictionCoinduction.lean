import Mathlib.CategoryTheory.Adjunction.Additive
import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.RationalCoinduction

noncomputable section

open CategoryTheory

namespace ClassicalFPP.RationalCoinduction

open GKModule

universe u

variable {B g : Type u} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : PairCoordinates B g) (Q : PairCoordinates B H)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)

local notation "Res" => restrictLieFunctor H.incl hinc hi
private abbrev coinducedObject (Z : GKModule.{u} Q) : GKModule.{u} P :=
  coinduced.{u, u, u} H Z hP

local notation "Coind" => coinducedObject H P Q hP

private abbrev counit (Z : GKModule.{u} Q) : (Coind Z).V →ₗ[ℂ] Z.V :=
  evaluation.{u, u, u} H Z hP

private theorem existsUnique_lift (Z : GKModule.{u} Q) (Y : GKModule.{u} P)
    (f : Y.V →ₗ[ℂ] Z.V) (hf : IntertwinesRestriction H.incl LinearMap.id Y Z f) :
    ∃! F : Y.V →ₗ[ℂ] (Coind Z).V, Y.Intertwines (Coind Z) F ∧ (counit H P Q hP Z).comp F = f :=
  (evaluation_isCounit.{u, u, u} H Z hP).2 Y f hf

private def restrictedCounit (Z : GKModule.{u} Q) : (Res).obj (Coind Z) ⟶ Z :=
  ofMap (counit H P Q hP Z) ((evaluation_isCounit.{u, u, u} H Z hP).1)

private theorem counit_comp_bijective (Y : GKModule.{u} P) (Z : GKModule.{u} Q) :
    Function.Bijective (fun F : Y ⟶ Coind Z ↦ (Res).map F ≫ restrictedCounit H P Q hP hi hinc Z) := by
  let e := restrictedCounit H P Q hP hi hinc Z
  constructor
  · intro F G h
    have hf := existsUnique_lift H P Q hP Z Y (linearMap ((Res).map G ≫ e))
      (morphism_intertwines ((Res).map G ≫ e))
    exact hom_ext (hf.unique ⟨morphism_intertwines F, congrArg (fun f ↦ linearMap f) h⟩
      ⟨morphism_intertwines G, rfl⟩)
  · intro f
    obtain ⟨F, hF, _⟩ := existsUnique_lift H P Q hP Z Y (linearMap f) (morphism_intertwines f)
    exact ⟨ofMap F hF.1, hom_ext hF.2⟩

private def counitHomEquiv (Y : GKModule.{u} P) (Z : GKModule.{u} Q) :
    (Y ⟶ Coind Z) ≃ ((Res).obj Y ⟶ Z) :=
  Equiv.ofBijective _ (counit_comp_bijective H P Q hP hi hinc Y Z)

local notation "E" => counitHomEquiv H P Q hP hi hinc

private theorem lieCoinduction_naturality (X Y : GKModule.{u} P) (Z : GKModule.{u} Q)
    (f : X ⟶ Y) (g : (Res).obj Y ⟶ Z) :
    (E X Z).symm ((Res).map f ≫ g) = f ≫ (E Y Z).symm g := by
  apply (E X Z).injective
  rw [Equiv.apply_symm_apply]
  have hg : (Res).map ((E Y Z).symm g) ≫ restrictedCounit H P Q hP hi hinc Z = g :=
    (E Y Z).apply_symm_apply g
  change (Res).map f ≫ g =
    (Res).map (f ≫ (E Y Z).symm g) ≫ restrictedCounit H P Q hP hi hinc Z
  rw [Functor.map_comp, Category.assoc, hg]

/-- Enveloping coinduction at a fixed compact group, with its rational action. -/
def lieCoinductionFunctor : GKModule.{u} Q ⥤ GKModule.{u} P :=
  Adjunction.rightAdjointOfEquiv (fun Y Z ↦ (E Y Z).symm)
    (lieCoinduction_naturality H P Q hP hi hinc)

/-- Rational enveloping coinduction is right adjoint to Lie restriction. -/
def lieCoinductionAdjunction : Res ⊣ lieCoinductionFunctor H P Q hP hi hinc :=
  Adjunction.adjunctionOfEquivRight (fun Y Z ↦ (E Y Z).symm)
    (lieCoinduction_naturality H P Q hP hi hinc)

instance : (lieCoinductionFunctor H P Q hP hi hinc).Additive :=
  (lieCoinductionAdjunction H P Q hP hi hinc).right_adjoint_additive

include hi hinc in
/-- Equivariant maps to coinduction are determined by evaluation at the unit. -/
theorem hom_ext_of_evaluation {Z : GKModule.{u} Q} {Y : GKModule.{u} P}
    {f g : Y ⟶ Coind Z}
    (he : (evaluation.{u, u, u} H Z hP).comp (linearMap f) =
      (evaluation.{u, u, u} H Z hP).comp (linearMap g)) : f = g :=
  (E Y Z).injective (GKModule.hom_ext he)

@[simp] theorem lieCoinduction_map_counit {Z W : GKModule.{u} Q} (f : Z ⟶ W) :
    (evaluation.{u, u, u} H W hP).comp
        (linearMap ((lieCoinductionFunctor H P Q hP hi hinc).map f)) =
      (linearMap f).comp (evaluation.{u, u, u} H Z hP) := by
  let e := restrictedCounit H P Q hP hi hinc Z
  have h : (E (Coind Z) W).symm (e ≫ f) =
      (lieCoinductionFunctor H P Q hP hi hinc).map f := by
    change _ = (E (Coind Z) W).symm
      (((Res).map (𝟙 (Coind Z)) ≫ e) ≫ f)
    exact congrArg (fun k : (Res).obj (Coind Z) ⟶ Z ↦ (E (Coind Z) W).symm (k ≫ f))
      ((congrArg (fun k ↦ k ≫ e) ((Res).map_id (Coind Z))).trans (Category.id_comp e)).symm
  rw [← h]
  exact congrArg (fun k : (Res).obj (Coind Z) ⟶ W ↦ linearMap k)
    ((E (Coind Z) W).apply_symm_apply (e ≫ f))

/-- Coinduction from the whole Lie algebra is evaluation at the unit
of its enveloping algebra, preserving the compact action. -/
def evaluationIsoOfSurjectiveInclusion (hs : Function.Surjective H.incl)
    (Y : GKModule.{u} P) : Coind ((Res).obj Y) ≅ Y := by
  let Z := (Res).obj Y
  let ev := restrictedCounit H P Q hP hi hinc Z
  let e : Coind Z ⟶ Y := ofMap (X := Coind Z) (Y := Y)
    (linearMap (X := (Res).obj (Coind Z)) (Y := Z) ev) ⟨by
    intro x v
    obtain ⟨a, rfl⟩ := hs x
    exact (morphism_intertwines ev).1 a v, (morphism_intertwines ev).2⟩
  let u : Y ⟶ Coind Z := (E Y Z).symm (𝟙 Z)
  have hu : (Res).map u ≫ ev = 𝟙 Z := (E Y Z).apply_symm_apply (𝟙 Z)
  have hleft : u ≫ e = 𝟙 Y :=
    hom_ext (congrArg (fun f : Z ⟶ Z ↦ linearMap f) hu)
  have hright : e ≫ u = 𝟙 (Coind Z) := by
    apply (E (Coind Z) Z).injective
    change (Res).map (e ≫ u) ≫ ev = (Res).map (𝟙 (Coind Z)) ≫ ev
    simp only [Functor.map_comp, Category.assoc, hu, Category.comp_id, Functor.map_id,
      Category.id_comp] <;> exact hom_ext rfl
  exact ⟨e, u, hright, hleft⟩

set_option backward.isDefEq.respectTransparency false in
theorem evaluationIsoOfSurjectiveInclusion_hom (hs : Function.Surjective H.incl)
    (Y : GKModule.{u} P) :
    linearMap (evaluationIsoOfSurjectiveInclusion H P Q hP hi hinc hs Y).hom =
      evaluation.{u, u, u} H ((Res).obj Y) hP := rfl

end ClassicalFPP.RationalCoinduction
