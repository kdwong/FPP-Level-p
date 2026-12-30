import ClassicalFPP.ZuckermanProductIntertwining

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

namespace ProductZuckerman

abbrev rightPart (X : Representations.{u} (PP)) :=
  rightProductPairRestriction (C := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (D := ℂ ⊗[ℝ] C)
    (P := PP) T (productPairCoordinates_rightRestriction P T) X

set_option maxHeartbeats 125000 in
theorem rightPart_atPoint (X : Representations.{u} (PP)) (b : productCoordinatePoints C) (v : X.V) :
    atPoint b.ofConv (rightPart T X).coaction v = secondAction T X b v := by
  have e := rightProductPairRestriction_atPoint (D := ℂ ⊗[ℝ] C)
    (F := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (g₀ := g) (h₀ := h)
    (T₀ := productPairCoordinates P T) T (productPairCoordinates_rightRestriction P T)
    X b.ofConv v
  have ep : (productPairCoordinates_rightRestriction P T).coordinate =
      productCoordinateSnd A C := rfl
  rw [ep] at e
  have hp := productPointHom_comp_snd A C (MonoidHom.id (productCoordinatePoints A))
    (MonoidHom.id (productCoordinatePoints C)) b
  change b.ofConv.comp (productCoordinateSnd A C).toAlgHom =
      ((productPoint A C) (1,b)).ofConv at hp
  rw [hp] at e
  exact e

theorem rightPart_colinear_of_secondAction (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] C))
    {X Y : Representations.{u} (PP)} (f : X.V →ₗ[ℂ] Y.V)
    (hf : ∀ b v, f (secondAction T X b v) = secondAction T Y b (f v)) :
    f.rTensor (ℂ ⊗[ℝ] C) ∘ₗ (rightPart T X).coact = (rightPart T Y).coact ∘ₗ f := by
  apply colinear_of_algebraicPoints (c := (rightPart T X).coaction)
    (d := (rightPart T Y).coaction) hC f
  intro b v
  exact (congrArg f (rightPart_atPoint T X (toConv b) v)).trans
    ((hf (toConv b) v).trans (rightPart_atPoint T Y (toConv b) (f v)).symm)

private theorem map_evaluation {D k : Type u} [CommRing D] [Bialgebra ℂ D]
    [LieRing k] [LieAlgebra ℂ k] {S : GKCoordinates D k} [S.Presentation]
    {X Y : Representations.{u} S} {f : X.V →ₗ[ℂ] Y.V}
    (hf : X.Intertwines Y f) (p : D →ₐ[ℂ] ℂ) (v : X.V) :
    f (atPoint p X.coaction v) = atPoint p Y.coaction (f v) :=
  (atPoint_natural (c := X.coaction) (d := Y.coaction) p f hf.2.symm v).symm

set_option maxHeartbeats 140000 in
theorem rightPart_colinear (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] C))
    {X Y : Representations.{u} (PP)} (f : X.V →ₗ[ℂ] Y.V) (hf : X.Intertwines Y f) :
    f.rTensor (ℂ ⊗[ℝ] C) ∘ₗ (rightPart T X).coact = (rightPart T Y).coact ∘ₗ f := by
  refine rightPart_colinear_of_secondAction T hC (X := X) (Y := Y) f ?_
  intro b v
  exact map_evaluation (S := PP) (X := X) (Y := Y) (f := f) hf
    ((productPoint A C) (1, b)).ofConv v

theorem first_second_commute (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (X : Representations.{u} (PP)) (a : productCoordinatePoints A)
    (b : productCoordinatePoints C) (v : X.V) :
    firstAction T X a (secondAction T X b v) =
      secondAction T X b (firstAction T X a v) := by
  have he := atPoint_natural (V := X.V) (W := X.V) a.ofConv
    (secondAction T X b) (rightCompact_intertwines_left T hA X b).2.symm v
  exact (leftPart_atPoint T X a (secondAction T X b v)).symm.trans
    (he.trans (congrArg (secondAction T X b) (leftPart_atPoint T X a v)))


end ProductZuckerman

/-- A finite-dimensional exterior compact module tensored with a
central injective module is injective. Extend on the central pair and
average over the exterior compact group to preserve the second action. -/
theorem isInjective_productPairTensor_of_finiteCompact
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] C))
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (integral : WithConv ((ℂ ⊗[ℝ] C) →ₗ[ℂ] ℂ))
    (hInt : CompactHecke.IsLeftIntegral integral) (hone : integral (1 : ℂ ⊗[ℝ] C) = 1)
    (hT : Function.Surjective T.inclusion) (I : Representations.{u} P) (hI : I.IsInjective)
    (N : Representations.{u} T) [FiniteDimensional ℂ N.V] :
    (productPairTensor P T hAc I N).IsInjective := by
  let W := productPairTensor P T hAc I N
  intro X Y i f hi hiinj hf
  have hic : (leftPart T X).Intertwines (leftPart T Y) i := by
    refine ⟨fun x v ↦ hi.1 (x, 0) v, ?_⟩
    symm
    apply colinear_of_algebraicPoints hA
    intro a v
    rw [leftPart_atPoint T X (toConv a), leftPart_atPoint T Y (toConv a)]
    exact (atPoint_intertwinesRestriction (AlgHom.id ℂ _) hi
      ((productPoint A C) (toConv a, 1)).ofConv v).symm
  have hfc := contractions_of_central_intertwines T hA X I N f (AlgHom.id ℂ (ℂ ⊗[ℝ] A))
    (fun x v ↦ (hf.1 (x, 0) v).trans (tensor_action_left T hAc I N x (f v)))
    (fun a v ↦ (atPoint_intertwinesRestriction (AlgHom.id ℂ _) hf
      ((productPoint A C) (a, 1)).ofConv v).symm.trans (tensor_atPoint_first T hAc I N a (f v)))
    (GKCoordinates.CompactRestriction.identity P) rfl
  have hfc' (l : Module.Dual ℂ N.V) :
      (leftPart T X).Intertwines I ((LinearMap.tensorComponent l).comp f) := hfc l
  obtain ⟨F, hFi, hF⟩ := exists_tensorExtension_of_finite
    (E := N.V) (X := leftPart T X) (Y := leftPart T Y) (I := I) hI i hic hiinj f hfc'
  have hFc := central_intertwines_of_contractions T Y I N F hF
  let c := (rightPart T Y).coaction
  let d := (rightPart T W).coaction
  let F₀ := CompactHecke.averageLinearMap c d integral F
  have hF₀ : (F₀.rTensor (ℂ ⊗[ℝ] C)).comp c.coact = d.coact.comp F₀ :=
    CompactHecke.averageLinearMap_colinear c d hC integral hInt F
  have hright := intertwines_of_full_compact (P := T) (X := rightPart T Y) (Y := rightPart T W) hT F₀ hF₀
  have hL (x : g) (v : Y.V) : F₀ (Y.action (x, 0) v) = W.action (x, 0) (F₀ v) := by
    apply CompactHecke.averageLinearMap_intertwines_endomorphism c d
    · intro p v
      rw [rightPart_atPoint T Y p, rightPart_atPoint T Y p]
      exact (rightCompact_intertwines_left T hA Y p).1 x v
    · intro p v
      rw [rightPart_atPoint T W p, rightPart_atPoint T W p]
      exact (rightCompact_intertwines_left T hA W p).1 x v
    · exact hC
    · intro v
      exact (hFc.1 x v).trans (tensor_action_left T hAc I N x (F v)).symm
  have hK (a : productCoordinatePoints A) (v : Y.V) : F₀ (firstAction T Y a v) = firstAction T W a (F₀ v) := by
    have commutes (Z : Representations.{u} (PP)) (p : productCoordinatePoints C) (w : Z.V) :
        atPoint p.ofConv (rightPart T Z).coaction (firstAction T Z a w) =
          firstAction T Z a (atPoint p.ofConv (rightPart T Z).coaction w) := by
      exact (rightPart_atPoint T Z p (firstAction T Z a w)).trans
        ((first_second_commute T hA Z a p w).symm.trans
          (congrArg (firstAction T Z a) (rightPart_atPoint T Z p w).symm))
    exact CompactHecke.averageLinearMap_intertwines_endomorphism c d
      (firstAction T Y a) (firstAction T W a) (commutes Y) (commutes W) hC integral F
      (fun v ↦ (hFc.2 a v).trans (tensor_atPoint_first T hAc I N a (F v)).symm) v
  have hE (b : productCoordinatePoints C) (v : Y.V) : F₀ (secondAction T Y b v) = secondAction T W b (F₀ v) := by
    exact (congrArg F₀ (rightPart_atPoint T Y b v).symm).trans
      ((atPoint_natural b.ofConv F₀ hF₀ v).symm.trans
        (rightPart_atPoint T W b (F₀ v)))
  have h := productIntertwinesRestriction_of_factors T (GKCoordinates.CompactRestriction.identity P)
    (Y := W) F₀ hAc hL hright.1 hK hE
  rw [productPairCoordinates_restrictFirst_identity_coordinate] at h
  exact ⟨F₀, h, CompactHecke.averageLinearMap_extend c d (rightPart T X).coaction hC integral hone i f
    (rightPart_colinear T hC i hi) (rightPart_colinear T hC f hf) F hFi⟩


end ClassicalFPP.Representations
