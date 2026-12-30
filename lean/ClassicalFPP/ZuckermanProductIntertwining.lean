import ClassicalFPP.ZuckermanProductActions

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

theorem productIntertwinesRestriction_of_factors
    {X : Representations.{u} (PP)} {Y : Representations.{u} (QQ)} (f : X.V →ₗ[ℂ] Y.V)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (hL : ∀ x v, f (X.action (x, 0) v) = Y.action (x, 0) (f v))
    (hR : ∀ x v, f (X.action (0, x) v) = Y.action (0, x) (f v))
    (hK : ∀ (a : productCoordinatePoints B) v,
      f (firstAction T X (toConv (a.ofConv.comp r.coordinate.toAlgHom)) v) = firstAction T Y a (f v))
    (hE : ∀ (a : productCoordinatePoints C) v, f (secondAction T X a v) = secondAction T Y a (f v)) :
    IntertwinesRestriction LieHom.id (rr).coordinate.toCoalgHom.toLinearMap X Y f := by
  apply (restrictCompact_intertwines_iff (rr) X Y f).mp
  constructor
  · intro ⟨x, y⟩ v
    change f (X.action (x, y) v) = Y.action (x, y) (f v)
    rw [show (x, y) = (x, (0 : h)) + ((0 : g), y) by simp]
    simp only [map_add, LinearMap.add_apply, hL, hR]
  · symm
    refine colinear_of_algebraicPoints hB f fun p v ↦ ?_
    let a := (productPointEquiv B C (toConv p)).1
    let b := (productPointEquiv B C (toConv p)).2
    have hp : p = ((productPoint B C) (a, b)).ofConv := by
      apply WithConv.toConv_injective
      apply (productPointEquiv B C).injective
      rw [productPointHom_equiv]
      exact (Prod.eta _).symm
    rw [restrictCompact_coaction]
    change f (atPoint (B := ℂ ⊗[ℝ] (B ⊗[ℝ] C)) p (corestrictRationalComodule
      (C := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (D := ℂ ⊗[ℝ] (B ⊗[ℝ] C))
      (rr).coordinate.toCoalgHom X.coaction) v) =
      atPoint p Y.coaction (f v)
    rw [SectionFour.pairCoordinate_corestrict_atPoint
      (B := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (C := ℂ ⊗[ℝ] (B ⊗[ℝ] C))
      (rr).coordinate X.coaction p v, hp, restriction_point T r,
      point_action_factor T X (toConv (a.ofConv.comp r.coordinate.toAlgHom)) b v,
      point_action_factor T Y a b (f v), hK, hE]

theorem central_intertwines_of_contractions
    (X : Representations.{u} (PP)) (G : Representations.{u} P) (N : Representations.{u} T)
    (F : X.V →ₗ[ℂ] G.V ⊗[ℂ] N.V)
    (hF : ∀ l : Module.Dual ℂ N.V, (leftPart T X).Intertwines G ((LinearMap.tensorComponent l).comp F)) :
    (∀ x v, F (X.action (x, 0) v) = (G.action x).rTensor N.V (F v)) ∧
      (∀ (a : productCoordinatePoints A) v, F (firstAction T X a v) = (atPoint a.ofConv G.coaction).rTensor N.V (F v)) := by
  constructor
  · intro x v
    apply tensor_eq_of_dual_components
    intro l
    rw [tensorComponent_left]
    exact (hF l).1 x v
  · intro a v
    apply tensor_eq_of_dual_components
    intro l
    rw [tensorComponent_left, ← leftPart_atPoint]
    exact (atPoint_intertwinesRestriction (AlgHom.id ℂ (ℂ ⊗[ℝ] A)) (hF l) a.ofConv v).symm

theorem contractions_of_central_intertwines
    {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : GKCoordinates (ℂ ⊗[ℝ] D) g} [S.Presentation] (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] D))
    (X : Representations.{u} (PP)) (G : Representations.{u} S) (N : Representations.{u} T)
    (F : X.V →ₗ[ℂ] G.V ⊗[ℂ] N.V) (b : (ℂ ⊗[ℝ] A) →ₐ[ℂ] (ℂ ⊗[ℝ] D))
    (hL : ∀ x v, F (X.action (x, 0) v) = (G.action x).rTensor N.V (F v))
    (hK : ∀ (a : productCoordinatePoints D) v, F (firstAction T X (toConv (a.ofConv.comp b)) v) =
      (atPoint a.ofConv G.coaction).rTensor N.V (F v))
    (hR : GKCoordinates.CompactRestriction P S) (he : hR.coordinate.toAlgHom = b) :
    ∀ l : Module.Dual ℂ N.V, IntertwinesRestriction LieHom.id b.toLinearMap
      (leftPart T X) G ((LinearMap.tensorComponent l).comp F) := by
  intro l
  subst b
  apply (restrictCompact_intertwines_iff hR (leftPart T X) G _).mp
  constructor
  · intro x v
    change LinearMap.tensorComponent l (F (X.action (x, 0) v)) =
      G.action x (LinearMap.tensorComponent l (F v))
    rw [hL, tensorComponent_left]
  · symm
    apply colinear_of_algebraicPoints hD
    intro p v
    rw [restrictCompact_coaction]
    change LinearMap.tensorComponent l (F (atPoint p (corestrictRationalComodule
      hR.coordinate.toCoalgHom (leftPart T X).coaction) v)) = _
    rw [SectionFour.pairCoordinate_corestrict_atPoint, leftPart_atPoint T X (toConv (p.comp hR.coordinate.toAlgHom)),
      hK, tensorComponent_left]
    rfl

theorem rightLie_intertwines_left (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (X : Representations.{u} (PP)) (y : h) :
    (leftPart T X).Intertwines (leftPart T X) (X.action (0, y)) := by
  constructor
  · intro x v
    have he := X.action.map_lie ((0 : g), y) (x, (0 : h))
    rw [show ⁅((0 : g), y), (x, (0 : h))⁆ = 0 by ext <;> simp, map_zero, Ring.lie_def] at he
    exact LinearMap.congr_fun (sub_eq_zero.mp he.symm) v
  · symm
    apply colinear_of_algebraicPoints hA
    intro a v
    change X.V at v
    have he : atPoint ((productPoint A C) (toConv a, 1)).ofConv (PP).adjoint (0, y) = (0, y) := by
      simpa only [productPoint, productPointHom_comp_inl, productPointHom_comp_inr,
        MonoidHom.id_apply, map_zero, atPoint_convOne] using
        product_adjoint_atPoint P T ((productPoint A C) (toConv a, 1)).ofConv (0, y)
    rw [leftPart_atPoint T X (toConv a), leftPart_atPoint T X (toConv a)]
    change X.action ((0 : g), y)
        (atPoint ((productPoint A C) (toConv a, 1)).ofConv X.coaction v) =
      atPoint ((productPoint A C) (toConv a, 1)).ofConv X.coaction
        (X.action ((0 : g), y) v)
    simpa only [he] using
      (evaluated_point_action X ((productPoint A C) (toConv a, 1)).ofConv ((0 : g), y) v).symm

theorem rightCompact_intertwines_left (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (X : Representations.{u} (PP)) (b : productCoordinatePoints C) :
    (leftPart T X).Intertwines (leftPart T X) (secondAction T X b) := by
  constructor
  · intro x v
    change X.V at v
    have he : atPoint ((productPoint A C) (1, b)).ofConv (PP).adjoint (x, 0) = (x, 0) := by
      simpa only [productPoint, productPointHom_comp_inl, productPointHom_comp_inr,
        MonoidHom.id_apply, map_zero, atPoint_convOne] using
        product_adjoint_atPoint P T ((productPoint A C) (1, b)).ofConv (x, 0)
    change atPoint ((productPoint A C) (1, b)).ofConv X.coaction
        (X.action (x, (0 : h)) v) =
      X.action (x, (0 : h)) (atPoint ((productPoint A C) (1, b)).ofConv X.coaction v)
    simpa only [he] using
      evaluated_point_action X ((productPoint A C) (1, b)).ofConv (x, (0 : h)) v
  · symm
    apply colinear_of_algebraicPoints hA
    intro a v
    change X.V at v
    rw [leftPart_atPoint T X (toConv a), leftPart_atPoint T X (toConv a)]
    change atPoint ((productPoint A C) (1, b)).ofConv X.coaction
        (atPoint ((productPoint A C) (toConv a, 1)).ofConv X.coaction v) =
      atPoint ((productPoint A C) (toConv a, 1)).ofConv X.coaction
        (atPoint ((productPoint A C) (1, b)).ofConv X.coaction v)
    have hp : (productPoint A C) (1, b) * (productPoint A C) (toConv a, 1) =
        (productPoint A C) (toConv a, 1) * (productPoint A C) (1, b) := by
      rw [← map_mul, ← map_mul]
      congr 1
      simp
    exact (evaluated_point_mul (D := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (V := X.V) X.coaction
      ((productPoint A C) (1, b)) ((productPoint A C) (toConv a, 1)) v).symm.trans
        ((congrArg (fun p : WithConv ((ℂ ⊗[ℝ] (A ⊗[ℝ] C)) →ₐ[ℂ] ℂ) ↦
            atPoint p.ofConv X.coaction v) hp).trans
          (evaluated_point_mul (D := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (V := X.V) X.coaction
            ((productPoint A C) (toConv a, 1)) ((productPoint A C) (1, b)) v))

theorem exterior_intertwines_of_counit
    (X : Representations.{u} (PP)) (Y : Representations.{u} Q)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (N : Representations.{u} T)
    (F : X.V →ₗ[ℂ] (Y.zuckermanModule hP r.coordinate.toCoalgHom.toLinearMap).V ⊗[ℂ] N.V)
    (hF : ∀ l : Module.Dual ℂ N.V,
      (leftPart T X).Intertwines (Y.zuckermanModule hP r.coordinate.toCoalgHom.toLinearMap)
        ((LinearMap.tensorComponent l).comp F))
    (a : X.V →ₗ[ℂ] X.V) (b : N.V →ₗ[ℂ] N.V)
    (ha : (leftPart T X).Intertwines (leftPart T X) a)
    (he : let e := Y.zuckermanCounit hP r.coordinate.toCoalgHom.toLinearMap
      ((e.rTensor N.V).comp F).comp a = (b.lTensor Y.V).comp ((e.rTensor N.V).comp F)) :
    F.comp a = (b.lTensor (Y.zuckermanModule hP r.coordinate.toCoalgHom.toLinearMap).V).comp F := by
  let G := Y.zuckermanModule hP r.coordinate.toCoalgHom.toLinearMap
  let e := Y.zuckermanCounit hP r.coordinate.toCoalgHom.toLinearMap
  apply zuckermanTensorLift_unique (leftPart T X) Y hP r.coordinate.toCoalgHom.toLinearMap
  · intro l
    simpa only [LinearMap.comp_assoc] using (intertwines_comp (hF l) ha)
  · intro l
    have heq : (LinearMap.tensorComponent l).comp (b.lTensor G.V) =
        LinearMap.tensorComponent (l.comp b) := LinearMap.ext (tensorComponent_right b l)
    rw [← LinearMap.comp_assoc, heq]
    exact hF (l.comp b)
  · change (e.rTensor N.V).comp (F.comp a) = (e.rTensor N.V).comp ((b.lTensor G.V).comp F)
    have hc : (b.lTensor Y.V).comp (e.rTensor N.V) = (e.rTensor N.V).comp (b.lTensor G.V) := by
      apply TensorProduct.ext'
      intro v w
      rfl
    calc
      (e.rTensor N.V).comp (F.comp a) = ((e.rTensor N.V).comp F).comp a :=
        (LinearMap.comp_assoc _ _ _).symm
      _ = (b.lTensor Y.V).comp ((e.rTensor N.V).comp F) := he
      _ = (e.rTensor N.V).comp ((b.lTensor G.V).comp F) := by
        rw [← LinearMap.comp_assoc, hc, LinearMap.comp_assoc]


end ProductZuckerman

end ClassicalFPP.Representations
