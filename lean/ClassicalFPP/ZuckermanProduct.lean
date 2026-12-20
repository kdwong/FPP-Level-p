import Lean.Parser.Extension
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.Assert
import ClassicalFPP.ZuckermanProductLift
import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.ProductCompactPoints
import ClassicalFPP.ZuckermanDerived
import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.CompactZuckermanComputation
import ClassicalFPP.ExactCompactMultiplicities
import ClassicalFPP.LieRangePair

/-! Algebraic Zuckerman induction when only the first compact factor changes. -/

noncomputable section

open CategoryTheory LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct RingTheory.LinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.PairModule

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local implicit_reducible] inflate restrictCompact restrictLieFunctor
attribute [local implicit_reducible] zuckermanFunctor productPairTensorRight

universe u

variable {A B C g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing C] [HopfAlgebra ℝ C] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : AlgebraicPair (ℂ ⊗[ℝ] A) g} {Q : AlgebraicPair (ℂ ⊗[ℝ] B) g}
  (T : AlgebraicPair (ℂ ⊗[ℝ] C) h) (r : AlgebraicPair.CompactRestriction P Q)

local notation "PP" => productAlgebraicPair P T
local notation "QQ" => productAlgebraicPair Q T
local notation "rr" => productAlgebraicPair_restrictFirst P T r

private theorem evaluated_point_mul {D V : Type*} [CommRing D] [Bialgebra ℂ D]
    [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ D V)
    (p q : WithConv (D →ₐ[ℂ] ℂ)) (v : V) :
    atPoint (p * q).ofConv c v = atPoint p.ofConv c (atPoint q.ofConv c v) := by
  let _ := c
  have h := (CompactHecke.comoduleAction (C := D) V).map_mul
    (toConv p.ofConv.toLinearMap) (toConv q.ofConv.toLinearMap)
  rw [← AlgHom.toLinearMap_convMul] at h
  exact LinearMap.congr_fun h v

private theorem evaluated_point_action {D k : Type*} [CommRing D] [Bialgebra ℂ D]
    [LieRing k] [LieAlgebra ℂ k] {S : AlgebraicPair D k}
    (Y : PairModule S) (p : D →ₐ[ℂ] ℂ) (x : k) (v : Y.V) :
    atPoint p Y.coaction (Y.action x v) =
      Y.action (atPoint p S.adjoint x) (atPoint p Y.coaction v) := by
  let _ := Y.coaction
  let _ := S.adjoint
  let _ := tensor ℂ D k Y.V
  obtain ⟨f, hf⟩ := Y.covariance
  have he := atPoint_natural p f.toLinearMap f.map_coact (x ⊗ₜ[ℂ] v)
  rw [atPoint_tensor p S.adjoint Y.coaction] at he
  simpa only [hf, TensorProduct.lift.tmul, LieHom.coe_toLinearMap] using he

private abbrev productCoordinatePoints (D : Type u) [CommRing D] [HopfAlgebra ℝ D] :=
  WithConv ((ℂ ⊗[ℝ] D) →ₐ[ℂ] ℂ)

private local instance productCoordinatePointGroup (D : Type u) [CommRing D] [HopfAlgebra ℝ D] :
    Group (productCoordinatePoints D) :=
  AlgHom.convGroup (R := ℂ) (A := ℂ ⊗[ℝ] D) (C := ℂ)

private abbrev productPoint (D C : Type u) [CommRing D] [HopfAlgebra ℝ D]
    [CommRing C] [HopfAlgebra ℝ C] :=
  productPointHom D C (G := productCoordinatePoints D) (H := productCoordinatePoints C)
    (MonoidHom.id (productCoordinatePoints D)) (MonoidHom.id (productCoordinatePoints C))

private abbrev firstAction {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : AlgebraicPair (ℂ ⊗[ℝ] D) g} (X : PairModule.{u} (productAlgebraicPair S T)) (a : productCoordinatePoints D) :=
  atPoint ((productPoint D C) (a, 1)).ofConv X.coaction

private abbrev secondAction {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : AlgebraicPair (ℂ ⊗[ℝ] D) g} (X : PairModule.{u} (productAlgebraicPair S T)) (a : productCoordinatePoints C) :=
  atPoint ((productPoint D C) (1, a)).ofConv X.coaction

private abbrev leftPart {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : AlgebraicPair (ℂ ⊗[ℝ] D) g} (X : PairModule.{u} (productAlgebraicPair S T)) :=
  @leftProductPairRestriction (ℂ ⊗[ℝ] (D ⊗[ℝ] C)) (ℂ ⊗[ℝ] D) g h
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (productAlgebraicPair S T) S (productAlgebraicPair_leftRestriction S T) X

private theorem leftPart_atPoint {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : AlgebraicPair (ℂ ⊗[ℝ] D) g} (X : PairModule.{u} (productAlgebraicPair S T)) (a : productCoordinatePoints D)
    (v : X.V) : atPoint a.ofConv (leftPart T X).coaction v = firstAction T X a v := by
  change atPoint (B := ℂ ⊗[ℝ] D) a.ofConv (corestrictRationalComodule
    (C := ℂ ⊗[ℝ] (D ⊗[ℝ] C)) (D := ℂ ⊗[ℝ] D)
    (productCoordinateFst D C).toCoalgHom X.coaction) v = _
  rw [SectionFour.pairCoordinate_corestrict_atPoint]
  exact congrArg (fun p ↦ atPoint p X.coaction v)
    (productPointHom_comp_fst D C (MonoidHom.id (productCoordinatePoints D))
      (MonoidHom.id (productCoordinatePoints C)) a)

private theorem restriction_point (a : productCoordinatePoints B) (b : productCoordinatePoints C) :
    ((productPoint B C) (a, b)).ofConv.comp (rr).coordinate.toAlgHom =
      ((productPoint A C) (toConv (a.ofConv.comp r.coordinate.toAlgHom), b)).ofConv := by
  apply WithConv.toConv_injective
  apply (productPointEquiv A C).injective
  apply Prod.ext <;> apply WithConv.ext
  · rw [productPointHom_equiv, productPointEquiv_fst]
    change (((productPoint B C) (a, b)).ofConv.comp
      ((rr).coordinate.comp (productCoordinateInl A C)).toAlgHom) = _
    rw [productAlgebraicPair_restrictFirst_coordinate, productCoordinateLift_inl]
    change ((((productPoint B C) (a, b)).ofConv.comp (productCoordinateInl B C).toAlgHom).comp
      r.coordinate.toAlgHom) = _
    rw [productPointHom_comp_inl]
    rfl
  · rw [productPointHom_equiv, productPointEquiv_snd]
    change ((productPoint B C) (a, b)).ofConv.comp
      ((rr).coordinate.comp (productCoordinateInr A C)).toAlgHom = _
    rw [productAlgebraicPair_restrictFirst_coordinate, productCoordinateLift_inr, productPointHom_comp_inr]

private theorem atPoint_intertwinesRestriction
    {D D' k : Type u} [CommRing D] [Bialgebra ℂ D] [CommRing D'] [Bialgebra ℂ D']
    [LieRing k] [LieAlgebra ℂ k] {S : AlgebraicPair D k} {S' : AlgebraicPair D' k}
    {X : PairModule.{u} S} {Y : PairModule.{u} S'} (p : D →ₐ[ℂ] D')
    {f : X.V →ₗ[ℂ] Y.V}
    (hf : IntertwinesRestriction LieHom.id p.toLinearMap X Y f) (a : D' →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint a Y.coaction (f v) = f (atPoint (a.comp p) X.coaction v) := by
  change LinearMap.tensorComponent a.toLinearMap ((Y.coact.comp f) v) = _
  rw [hf.2, LinearMap.comp_apply, LinearMap.tensorComponent_map]
  rfl

private theorem tensor_action_left {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : AlgebraicPair (ℂ ⊗[ℝ] D) g} (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (D ⊗[ℝ] C)))
    (M : PairModule.{u} S) (N : PairModule.{u} T) (x : g) (v : M.V ⊗[ℂ] N.V) :
    (productPairTensor S T hD M N).action (x, 0) v = (M.action x).rTensor N.V v := by
  have he : (productPairTensor S T hD M N).action (x, 0) = (M.action x).rTensor N.V := by
    apply TensorProduct.ext'
    intro a b
    change M.V at a
    change N.V at b
    exact (productPairTensor_action_tmul S T hD M N (x, 0) a b).trans
      (by
        simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero]
        rfl)
  exact LinearMap.congr_fun he v

private theorem tensor_action_right {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : AlgebraicPair (ℂ ⊗[ℝ] D) g} (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (D ⊗[ℝ] C)))
    (M : PairModule.{u} S) (N : PairModule.{u} T) (x : h) (v : M.V ⊗[ℂ] N.V) :
    (productPairTensor S T hD M N).action (0, x) v = (N.action x).lTensor M.V v := by
  have he : (productPairTensor S T hD M N).action (0, x) = (N.action x).lTensor M.V := by
    apply TensorProduct.ext'
    intro a b
    change M.V at a
    change N.V at b
    exact (productPairTensor_action_tmul S T hD M N (0, x) a b).trans
      (by
        simp only [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add]
        rfl)
  exact LinearMap.congr_fun he v

private theorem tensor_atPoint_first {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : AlgebraicPair (ℂ ⊗[ℝ] D) g} (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (D ⊗[ℝ] C)))
    (M : PairModule.{u} S) (N : PairModule.{u} T) (a : productCoordinatePoints D) (v : M.V ⊗[ℂ] N.V) :
    firstAction T (productPairTensor S T hD M N) a v = (atPoint a.ofConv M.coaction).rTensor N.V v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul v w =>
    rw [productPairTensor_atPoint, productPointHom_comp_inl, productPointHom_comp_inr]
    simp [atPoint_convOne]

private theorem tensor_atPoint_second {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : AlgebraicPair (ℂ ⊗[ℝ] D) g} (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (D ⊗[ℝ] C)))
    (M : PairModule.{u} S) (N : PairModule.{u} T) (a : productCoordinatePoints C) (v : M.V ⊗[ℂ] N.V) :
    secondAction T (productPairTensor S T hD M N) a v = (atPoint a.ofConv N.coaction).lTensor M.V v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul v w =>
    rw [productPairTensor_atPoint, productPointHom_comp_inl, productPointHom_comp_inr]
    simp [atPoint_convOne]

private theorem tensorComponent_left {U V : Type u} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (a : U →ₗ[ℂ] U) (l : Module.Dual ℂ V) (z : U ⊗[ℂ] V) :
    LinearMap.tensorComponent l (a.rTensor V z) = a (LinearMap.tensorComponent l z) := by
  simp only [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]

private theorem tensorComponent_right {U V : Type u} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (a : V →ₗ[ℂ] V) (l : Module.Dual ℂ V) (z : U ⊗[ℂ] V) :
    LinearMap.tensorComponent l (a.lTensor U z) = LinearMap.tensorComponent (l.comp a) z := by
  simp only [LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]

private theorem point_action_factor {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : AlgebraicPair (ℂ ⊗[ℝ] D) g} (X : PairModule.{u} (productAlgebraicPair S T))
    (a : productCoordinatePoints D) (b : productCoordinatePoints C) (v : X.V) :
    atPoint ((productPoint D C) (a, b)).ofConv X.coaction v =
      firstAction T X a (secondAction T X b v) := by
  have hp : (productPoint D C) (a, b) =
      (productPoint D C) (a, 1) * (productPoint D C) (1, b) := by
    simpa only [Prod.mk_mul_mk, mul_one, one_mul] using
      (productPoint D C).map_mul (a, 1) (1, b)
  change atPoint ((productPoint D C) (a, b)).ofConv X.coaction v =
    atPoint ((productPoint D C) (a, 1)).ofConv X.coaction
      (atPoint ((productPoint D C) (1, b)).ofConv X.coaction v)
  exact (congrArg (fun p : WithConv ((ℂ ⊗[ℝ] (D ⊗[ℝ] C)) →ₐ[ℂ] ℂ) ↦
      atPoint p.ofConv X.coaction v) hp).trans
    (evaluated_point_mul
      (D := ℂ ⊗[ℝ] (D ⊗[ℝ] C)) (V := X.V) X.coaction
      ((productPoint D C) (a, 1)) ((productPoint D C) (1, b)) v)

private theorem productIntertwinesRestriction_of_factors
    {X : PairModule.{u} (PP)} {Y : PairModule.{u} (QQ)} (f : X.V →ₗ[ℂ] Y.V)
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
    change f (atPoint (B := ℂ ⊗[ℝ] (B ⊗[ℝ] C)) p (corestrictRationalComodule
      (C := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (D := ℂ ⊗[ℝ] (B ⊗[ℝ] C))
      (rr).coordinate.toCoalgHom X.coaction) v) =
      atPoint p Y.coaction (f v)
    rw [SectionFour.pairCoordinate_corestrict_atPoint
      (B := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (C := ℂ ⊗[ℝ] (B ⊗[ℝ] C))
      (rr).coordinate X.coaction p v, hp, restriction_point T r,
      point_action_factor T X (toConv (a.ofConv.comp r.coordinate.toAlgHom)) b v,
      point_action_factor T Y a b (f v), hK, hE]

private theorem central_intertwines_of_contractions
    (X : PairModule.{u} (PP)) (G : PairModule.{u} P) (N : PairModule.{u} T)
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

private theorem contractions_of_central_intertwines
    {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : AlgebraicPair (ℂ ⊗[ℝ] D) g} (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] D))
    (X : PairModule.{u} (PP)) (G : PairModule.{u} S) (N : PairModule.{u} T)
    (F : X.V →ₗ[ℂ] G.V ⊗[ℂ] N.V) (b : (ℂ ⊗[ℝ] A) →ₐ[ℂ] (ℂ ⊗[ℝ] D))
    (hL : ∀ x v, F (X.action (x, 0) v) = (G.action x).rTensor N.V (F v))
    (hK : ∀ (a : productCoordinatePoints D) v, F (firstAction T X (toConv (a.ofConv.comp b)) v) =
      (atPoint a.ofConv G.coaction).rTensor N.V (F v))
    (hR : AlgebraicPair.CompactRestriction P S) (he : hR.coordinate.toAlgHom = b) :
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
    change LinearMap.tensorComponent l (F (atPoint p (corestrictRationalComodule
      hR.coordinate.toCoalgHom (leftPart T X).coaction) v)) = _
    rw [SectionFour.pairCoordinate_corestrict_atPoint, leftPart_atPoint T X (toConv (p.comp hR.coordinate.toAlgHom)),
      hK, tensorComponent_left]
    rfl

private theorem rightLie_intertwines_left (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (X : PairModule.{u} (PP)) (y : h) :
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

private theorem rightCompact_intertwines_left (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (X : PairModule.{u} (PP)) (b : productCoordinatePoints C) :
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

private theorem exterior_intertwines_of_counit
    (X : PairModule.{u} (PP)) (Y : PairModule.{u} Q)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (N : PairModule.{u} T)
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

/-- The degree-zero Zuckerman comparison preserves the full exterior
action. The evaluating morphism is the tensor of the central counit
with the identity of the unchanged module. -/
theorem isZuckerman_productPairTensor
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Y : PairModule.{u} Q) (N : PairModule.{u} T) :
    IsZuckerman (rr).coordinate.toCoalgHom.toLinearMap
      (productPairTensor Q T hBc Y N)
      (productPairTensor P T hAc (Y.zuckermanModule hP r.coordinate.toCoalgHom.toLinearMap) N)
      ((Y.zuckermanCounit hP r.coordinate.toCoalgHom.toLinearMap).rTensor N.V) := by
  let Z := productPairTensor Q T hBc Y N
  let G := Y.zuckermanModule hP r.coordinate.toCoalgHom.toLinearMap
  let W := productPairTensor P T hAc G N
  let e := Y.zuckermanCounit hP r.coordinate.toCoalgHom.toLinearMap
  let er := e.rTensor N.V
  have he := (isZuckerman_zuckermanModule Y hP r.coordinate.toCoalgHom.toLinearMap).1
  constructor
  · apply productIntertwinesRestriction_of_factors T r (X := W) (Y := Z) er hBc
    · intro x v
      rw [tensor_action_left T hAc, tensor_action_left T hBc]
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul v w =>
          change G.V at v
          change N.V at w
          change e (G.action x v) ⊗ₜ[ℂ] w = Y.action x (e v) ⊗ₜ[ℂ] w
          exact congrArg (fun u : Y.V ↦ u ⊗ₜ[ℂ] w) (he.1 x v)
    · intro x v
      rw [tensor_action_right T hAc, tensor_action_right T hBc]
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul v w =>
          change G.V at v
          change N.V at w
          rfl
    · intro a v
      rw [tensor_atPoint_first T hAc, tensor_atPoint_first T hBc]
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul v w =>
          change G.V at v
          change N.V at w
          change e (atPoint (a.ofConv.comp r.coordinate.toAlgHom) G.coaction v) ⊗ₜ[ℂ] w =
            atPoint a.ofConv Y.coaction (e v) ⊗ₜ[ℂ] w
          exact congrArg (fun u : Y.V ↦ u ⊗ₜ[ℂ] w)
            (atPoint_intertwinesRestriction r.coordinate.toAlgHom he a.ofConv v).symm
    · intro a v
      rw [tensor_atPoint_second T hAc, tensor_atPoint_second T hBc]
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul v w =>
          change G.V at v
          change N.V at w
          rfl
  · intro X f hf
    change X.V →ₗ[ℂ] Y.V ⊗[ℂ] N.V at f
    have hL (x : g) (v : X.V) : f (X.action (x, 0) v) = (Y.action x).rTensor N.V (f v) := by
      exact (hf.1 (x, 0) v).trans (tensor_action_left T hBc Y N x (f v))
    have hK (a : productCoordinatePoints B) (v : X.V) :
        f (firstAction T X (toConv (a.ofConv.comp r.coordinate.toAlgHom)) v) =
          (atPoint a.ofConv Y.coaction).rTensor N.V (f v) := by
      have hp := atPoint_intertwinesRestriction (rr).coordinate.toAlgHom hf
        ((productPoint B C) (a, 1)).ofConv v
      rw [restriction_point T r] at hp
      exact hp.symm.trans (tensor_atPoint_first T hBc Y N a (f v))
    obtain ⟨F, hFe, hF⟩ := exists_zuckermanTensorLift (leftPart T X) Y hP r.coordinate.toCoalgHom.toLinearMap f
      (contractions_of_central_intertwines T hB X Y N f r.coordinate.toAlgHom hL hK r rfl)
    change X.V →ₗ[ℂ] G.V ⊗[ℂ] N.V at F
    change (e.rTensor N.V).comp F = f at hFe
    change ∀ l : Module.Dual ℂ N.V,
      (leftPart T X).Intertwines G ((LinearMap.tensorComponent l).comp F) at hF
    have hcentral := central_intertwines_of_contractions T X G N F hF
    have hright (x : h) (v : X.V) : F (X.action (0, x) v) = (N.action x).lTensor G.V (F v) := by
      have hh : f.comp (X.action (0, x)) = ((N.action x).lTensor Y.V).comp f := by
        apply LinearMap.ext
        intro v
        exact (hf.1 (0, x) v).trans (tensor_action_right T hBc Y N x (f v))
      exact LinearMap.congr_fun (exterior_intertwines_of_counit T r X Y hP N F hF
        (X.action (0, x)) (N.action x) (rightLie_intertwines_left T hA X x) (by
          change ((e.rTensor N.V).comp F).comp (X.action (0, x)) =
            ((N.action x).lTensor Y.V).comp ((e.rTensor N.V).comp F)
          rw [hFe]
          exact hh)) v
    have hcompact (b : productCoordinatePoints C) (v : X.V) :
        F (secondAction T X b v) = (atPoint b.ofConv N.coaction).lTensor G.V (F v) := by
      have h₁ : toConv ((1 : productCoordinatePoints B).ofConv.comp r.coordinate.toAlgHom) = (1 : productCoordinatePoints A) := by
        apply WithConv.ext
        apply AlgHom.ext
        intro z
        simp only [ofConv_toConv, AlgHom.comp_apply, AlgHom.convOne_apply,
          CoalgHomClass.counit_comp_apply]
        exact congrArg (algebraMap ℂ ℂ) (CoalgHomClass.counit_comp_apply r.coordinate z)
      have hh : f.comp (secondAction T X b) = ((atPoint b.ofConv N.coaction).lTensor Y.V).comp f := by
        apply LinearMap.ext
        intro v
        have hp := atPoint_intertwinesRestriction (rr).coordinate.toAlgHom hf
          ((productPoint B C) (1, b)).ofConv v
        rw [restriction_point T r, h₁] at hp
        exact hp.symm.trans (tensor_atPoint_second T hBc Y N b (f v))
      exact LinearMap.congr_fun (exterior_intertwines_of_counit T r X Y hP N F hF
        (secondAction T X b) (atPoint b.ofConv N.coaction) (rightCompact_intertwines_left T hA X b)
        (by
          change ((e.rTensor N.V).comp F).comp (secondAction T X b) =
            ((atPoint b.ofConv N.coaction).lTensor Y.V).comp ((e.rTensor N.V).comp F)
          rw [hFe]
          exact hh)) v
    have hFX : X.Intertwines W F := by
      have hh := productIntertwinesRestriction_of_factors T (AlgebraicPair.CompactRestriction.identity P)
        (Y := W) F hAc
        (fun x v ↦ (hcentral.1 x v).trans (tensor_action_left T hAc G N x (F v)).symm)
        (fun x v ↦ (hright x v).trans (tensor_action_right T hAc G N x (F v)).symm)
        (fun a v ↦ (hcentral.2 a v).trans (tensor_atPoint_first T hAc G N a (F v)).symm)
        (fun a v ↦ (hcompact a v).trans (tensor_atPoint_second T hAc G N a (F v)).symm)
      rwa [productAlgebraicPair_restrictFirst_identity_coordinate] at hh
    refine ⟨F, ⟨hFX, hFe⟩, ?_⟩
    intro F' hF'
    apply zuckermanTensorLift_unique (leftPart T X) Y hP r.coordinate.toCoalgHom.toLinearMap _ hF
      (hF'.2.trans hFe.symm)
    exact contractions_of_central_intertwines T hA X G N F' (AlgHom.id ℂ (ℂ ⊗[ℝ] A))
      (fun x v ↦ (hF'.1.1 (x, 0) v).trans (tensor_action_left T hAc G N x (F' v)))
      (fun a v ↦ (atPoint_intertwinesRestriction (AlgHom.id ℂ _) hF'.1
        ((productPoint A C) (a, 1)).ofConv v).symm.trans (tensor_atPoint_first T hAc G N a (F' v)))
      (AlgebraicPair.CompactRestriction.identity P) rfl

/-- The degree-zero comparison is natural in the module for the first
pair. It is the comparison over the original inducing counit. -/
def zuckermanProductIso
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hPP : EnvelopingCoaction.PreservesBracket (PP).adjoint) (N : PairModule.{u} T) :
    zuckermanFunctor.{u, u} hP r.coordinate.toCoalgHom.toLinearMap ⋙ productPairTensorRight P T hAc N ≅
      productPairTensorRight Q T hBc N ⋙
        zuckermanFunctor.{u, u} hPP (rr).coordinate.toCoalgHom.toLinearMap := by
  let h (Y : PairModule.{u} Q) := isZuckerman_productPairTensor T r hA hB hAc hBc hP Y N
  let k (Y : PairModule.{u} Q) := isZuckerman_zuckermanModule
    (productPairTensor Q T hBc Y N) hPP (rr).coordinate.toCoalgHom.toLinearMap
  refine NatIso.ofComponents (fun Y ↦ (h Y).iso (k Y)) ?_
  intro Y Y' f
  apply (k Y').hom_ext
  have hf := (isZuckerman_zuckermanModule Y hP r.coordinate.toCoalgHom.toLinearMap).counit_map
    (isZuckerman_zuckermanModule Y' hP r.coordinate.toCoalgHom.toLinearMap) f
  change (Y'.zuckermanCounit hP r.coordinate.toLinearMap).comp
      (linearMap ((zuckermanFunctor hP r.coordinate.toLinearMap).map f)) =
    (linearMap f).comp (Y.zuckermanCounit hP r.coordinate.toLinearMap) at hf
  have hfProd :
      ((productPairTensor Q T hBc Y' N).zuckermanCounit hPP (rr).coordinate.toLinearMap).comp
        (linearMap ((zuckermanFunctor hPP (rr).coordinate.toLinearMap).map
          ((productPairTensorRight Q T hBc N).map f))) =
      (linearMap ((productPairTensorRight Q T hBc N).map f)).comp
        ((productPairTensor Q T hBc Y N).zuckermanCounit hPP (rr).coordinate.toLinearMap) :=
    (k Y).counit_map (k Y') ((productPairTensorRight Q T hBc N).map f)
  simp only [Functor.comp_map, linearMap_comp, ← LinearMap.comp_assoc,
    IsZuckerman.counit_iso_hom]
  rw [hfProd, LinearMap.comp_assoc, IsZuckerman.counit_iso_hom]
  change ((Y'.zuckermanCounit hP r.coordinate.toLinearMap).rTensor N.V).comp
      ((linearMap ((zuckermanFunctor hP r.coordinate.toLinearMap).map f)).rTensor N.V) =
    ((linearMap f).rTensor N.V).comp
      ((Y.zuckermanCounit hP r.coordinate.toLinearMap).rTensor N.V)
  simpa only [LinearMap.rTensor_comp] using congrArg (fun a ↦ a.rTensor N.V) hf

/-- The product comparison in derived degree `n`. It suffices that
the exterior tensor functor preserve injectives after restriction of
the exterior Lie algebra, with the corresponding restriction on
the target detecting isomorphisms. -/
def zuckermanDerivedProductIsoObj
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hPP : EnvelopingCoaction.PreservesBracket (PP).adjoint)
    (hQQ : EnvelopingCoaction.PreservesBracket (QQ).adjoint)
    (N : PairModule.{u} T)
    {D₀ C₀ : Type*} [Category* D₀] [Abelian D₀] [Category* C₀] [Abelian C₀]
    (R : PairModule.{u} (PP) ⥤ D₀) (S : PairModule.{u} (QQ) ⥤ C₀) {Γ₀ : C₀ ⥤ D₀}
    [R.Additive] [S.Additive] [Γ₀.Additive] [R.PreservesHomology] [S.PreservesHomology]
    [R.ReflectsIsomorphisms] [S.PreservesInjectiveObjects]
    [(productPairTensorRight Q T hBc N ⋙ S).PreservesInjectiveObjects]
    (ξ : zuckermanFunctor.{u, u} hPP (rr).coordinate.toCoalgHom.toLinearMap ⋙ R ≅ S ⋙ Γ₀)
    (Y : PairModule.{u} Q) (n : ℕ) :
    productPairTensor P T hAc ((zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n).obj Y) N ≅
      (zuckermanDerived hPP hQQ (rr).coordinate.toCoalgHom.toLinearMap n).obj
        (productPairTensor Q T hBc Y N) := by
  letI := enoughInjectives hQ
  letI := enoughInjectives hQQ
  exact RightDerived.projectionIsoObjAfterRestriction
    (productPairTensorRight P T hAc N) (productPairTensorRight Q T hBc N) R S
    (InjectiveResolution.of Y) (InjectiveResolution.of (productPairTensor Q T hBc Y N))
    (zuckermanProductIso T r hA hB hAc hBc hP hPP N) ξ n

private abbrev rightPart (X : PairModule.{u} (PP)) :=
  @rightProductPairRestriction (ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (ℂ ⊗[ℝ] C) g h
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (PP) T (productAlgebraicPair_rightRestriction P T) X

private theorem rightPart_atPoint (X : PairModule.{u} (PP)) (b : productCoordinatePoints C) (v : X.V) :
    atPoint b.ofConv (rightPart T X).coaction v = secondAction T X b v := by
  change atPoint (B := ℂ ⊗[ℝ] C) b.ofConv (corestrictRationalComodule
    (C := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (D := ℂ ⊗[ℝ] C)
    (productCoordinateSnd A C).toCoalgHom X.coaction) v = _
  rw [SectionFour.pairCoordinate_corestrict_atPoint]
  exact congrArg (fun p ↦ atPoint p X.coaction v)
    (productPointHom_comp_snd A C (MonoidHom.id (productCoordinatePoints A))
      (MonoidHom.id (productCoordinatePoints C)) b)

private theorem rightPart_colinear_of_secondAction (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] C))
    {X Y : PairModule.{u} (PP)} (f : X.V →ₗ[ℂ] Y.V)
    (hf : ∀ b v, f (secondAction T X b v) = secondAction T Y b (f v)) :
    f.rTensor (ℂ ⊗[ℝ] C) ∘ₗ (rightPart T X).coact = (rightPart T Y).coact ∘ₗ f := by
  apply colinear_of_algebraicPoints (c := (rightPart T X).coaction)
    (d := (rightPart T Y).coaction) hC f
  intro b v
  exact (congrArg f (rightPart_atPoint T X (toConv b) v)).trans
    ((hf (toConv b) v).trans (rightPart_atPoint T Y (toConv b) (f v)).symm)

private theorem rightPart_colinear (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] C))
    {X Y : PairModule.{u} (PP)} (f : X.V →ₗ[ℂ] Y.V) (hf : X.Intertwines Y f) :
    f.rTensor (ℂ ⊗[ℝ] C) ∘ₗ (rightPart T X).coact = (rightPart T Y).coact ∘ₗ f := by
  exact (restrictCompact_map (productAlgebraicPair_rightRestriction P T) hf).2.symm

private theorem first_second_commute (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (X : PairModule.{u} (PP)) (a : productCoordinatePoints A)
    (b : productCoordinatePoints C) (v : X.V) :
    firstAction T X a (secondAction T X b v) =
      secondAction T X b (firstAction T X a v) := by
  have he := atPoint_natural (V := X.V) (W := X.V) a.ofConv
    (secondAction T X b) (rightCompact_intertwines_left T hA X b).2.symm v
  exact (leftPart_atPoint T X a (secondAction T X b v)).symm.trans
    (he.trans (congrArg (secondAction T X b) (leftPart_atPoint T X a v)))

/-- A finite-dimensional exterior compact module tensored with a
central injective module is injective. Extend on the central pair and
average over the exterior compact group to preserve the second action. -/
theorem isInjective_productPairTensor_of_finiteCompact
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] C))
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (integral : WithConv ((ℂ ⊗[ℝ] C) →ₗ[ℂ] ℂ))
    (hInt : CompactHecke.IsLeftIntegral integral) (hone : integral (1 : ℂ ⊗[ℝ] C) = 1)
    (hT : Function.Surjective T.inclusion) (I : PairModule.{u} P) (hI : I.IsInjective)
    (N : PairModule.{u} T) [FiniteDimensional ℂ N.V] :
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
    (AlgebraicPair.CompactRestriction.identity P) rfl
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
    have commutes (Z : PairModule.{u} (PP)) (p : productCoordinatePoints C) (w : Z.V) :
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
  have h := productIntertwinesRestriction_of_factors T (AlgebraicPair.CompactRestriction.identity P)
    (Y := W) F₀ hAc hL hright.1 hK hE
  rw [productAlgebraicPair_restrictFirst_identity_coordinate] at h
  exact ⟨F₀, h, CompactHecke.averageLinearMap_extend c d (rightPart T X).coaction hC integral hone i f
    (rightPart_colinear T hC i hi) (rightPart_colinear T hC f hf) F hFi⟩

section CompactSummands

local notation "K" => ℂ ⊗[ℝ] C
local notation "J" => Quotient (CompactType.isomorphismSetoid C)

private theorem atPoint_mem_isotypic (N : PairModule.{u} T) (τ : CompactType C)
    (a : K →ₐ[ℂ] ℂ) {v : N.V} (hv : v ∈ τ.isotypic N.coaction) :
    atPoint a N.coaction v ∈ τ.isotypic N.coaction := by
  letI := N.coaction
  let S := τ.isotypicComodule N.coaction
  have hv' : v ∈ S := by
    change v ∈ S.toSubmodule
    simpa only [S, CompactType.isotypicComodule_toSubmodule] using hv
  have hs := S.rid_lTensor_coact_mem a.toLinearMap hv'
  change atPoint a N.coaction v ∈ S.toSubmodule at hs
  simpa only [S, CompactType.isotypicComodule_toSubmodule] using hs

private def compactSummand (hC : AlgebraicPointsSeparate K) (hT : Function.Surjective T.inclusion)
    (N : PairModule.{u} T) (τ : CompactType C) : N.StableSubmodule := by
  letI := N.coaction
  let U := subcomoduleOfAlgebraicPoints hC N.coaction (τ.isotypic N.coaction)
    (fun a v hv ↦ atPoint_mem_isotypic T N τ a hv)
  refine ⟨U, ?_⟩
  intro x v hv
  obtain ⟨D, rfl⟩ := hT x
  let u : U := ⟨v, hv⟩
  letI := U.instComodule
  have hd := differential_natural D U.subtype u
  rw [LinearMap.congr_fun (N.differential D) v]
  change coactComponent (tangentFunctional K D) (U.subtype u) ∈ U
  rw [hd]
  exact (coactComponent (tangentFunctional K D) u).property

private def compactSummandProjection (hC : AlgebraicPointsSeparate K)
    (hred : IsLinearlyReductive.{u} K) (hT : Function.Surjective T.inclusion)
    (N : PairModule.{u} T) (i : J) : N ⟶ (compactSummand T hC hT N i.out).asPairModule := by
  let U := compactSummand T hC hT N i.out
  let p : N.V →ₗ[ℂ] U.asPairModule.V := CompactType.isotypicProjection hC hred N.coaction i
  apply ofMap p
  apply intertwines_of_full_compact (P := T) hT p
  apply colinear_of_algebraicPoints hC
  intro a v
  apply Subtype.ext
  have e := atPoint_natural a U.inclusion U.inclusion_intertwines.2.symm (p v)
  change U.inclusion (p (atPoint a N.coaction v)) =
    U.inclusion (atPoint a U.asPairModule.coaction (p v))
  rw [← e]
  exact CompactType.isotypicProjection_of_preserving hC hred (atPoint a N.coaction)
    (fun i v hv ↦ atPoint_mem_isotypic T N i.out a hv) i v

private theorem right_type_point (X : PairModule.{u} (PP)) (τ : CompactType C) (b : productCoordinatePoints C)
    {v : X.V} (hv : v ∈ τ.isotypic (rightPart T X).coaction) :
    secondAction T X b v ∈ τ.isotypic (rightPart T X).coaction := by
  rw [← rightPart_atPoint T X b]
  exact atPoint_mem_isotypic T (rightPart T X) τ b.ofConv hv

private theorem centralLie_preserves_right_type (hC : AlgebraicPointsSeparate K)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (X : PairModule.{u} (PP))
    (τ : CompactType C) (x : g) {v : X.V} (hv : v ∈ τ.isotypic (rightPart T X).coaction) :
    X.action (x, 0) v ∈ τ.isotypic (rightPart T X).coaction := by
  apply CompactType.map_mem_isotypic τ (X.action (x, 0)) _ hv
  apply rightPart_colinear_of_secondAction T hC (X.action (x, 0))
  intro p w
  have he := (rightCompact_intertwines_left T hA X p).1 x w
  change secondAction T X p (X.action (x, 0) w) =
    X.action (x, 0) (secondAction T X p w) at he
  exact he.symm

private theorem centralPoint_preserves_right_type (hC : AlgebraicPointsSeparate K)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (X : PairModule.{u} (PP))
    (τ : CompactType C) (a : productCoordinatePoints A) {v : X.V} (hv : v ∈ τ.isotypic (rightPart T X).coaction) :
    firstAction T X a v ∈ τ.isotypic (rightPart T X).coaction := by
  apply CompactType.map_mem_isotypic τ (firstAction T X a) _ hv
  apply rightPart_colinear_of_secondAction T hC (firstAction T X a)
  intro p w
  exact first_second_commute T hA X a p w

private theorem equality_on_rightType (hC : AlgebraicPointsSeparate K)
    (hred : IsLinearlyReductive.{u} K) (hT : Function.Surjective T.inclusion)
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (I : PairModule.{u} P) (N : PairModule.{u} T) (X : PairModule.{u} (PP))
    (f : X.V →ₗ[ℂ] I.V ⊗[ℂ] N.V)
    (hf : X.Intertwines (productPairTensor P T hAc I N) f) (i : J)
    (v : i.out.isotypic (rightPart T X).coaction) :
    TensorProduct.map LinearMap.id
      ((compactSummand T hC hT N i.out).inclusion.comp
        (linearMap (compactSummandProjection T hC hred hT N i))) (f v) = f v := by
  let W := productPairTensor P T hAc I N
  let p := (compactSummand T hC hT N i.out).inclusion.comp
    (linearMap (compactSummandProjection T hC hred hT N i))
  apply (TensorProduct.comm ℂ I.V N.V).injective
  rw [← TensorProduct.map_comm]
  apply tensor_eq_of_dual_components
  intro l
  change LinearMap.tensorComponent l
      (p.rTensor I.V ((TensorProduct.comm ℂ I.V N.V) (f v))) =
    LinearMap.tensorComponent l ((TensorProduct.comm ℂ I.V N.V) (f v))
  rw [tensorComponent_left]
  let F : X.V →ₗ[ℂ] N.V := (LinearMap.tensorComponent l).comp
    ((TensorProduct.comm ℂ I.V N.V).toLinearMap.comp f)
  have hF : F.rTensor K ∘ₗ (rightPart T X).coact = N.coact ∘ₗ F := by
    apply colinear_of_algebraicPoints hC
    intro b x
    rw [rightPart_atPoint T X (toConv b)]
    have he := atPoint_intertwinesRestriction (AlgHom.id ℂ _) hf
      ((productPoint A C) (1, toConv b)).ofConv x
    change secondAction T W (toConv b) (f x) = f (secondAction T X (toConv b) x) at he
    rw [tensor_atPoint_second T hAc I N] at he
    change LinearMap.tensorComponent l (TensorProduct.comm ℂ I.V N.V
      (f (secondAction T X (toConv b) x))) = atPoint b N.coaction (F x)
    rw [← he, LinearMap.lTensor_def, ← TensorProduct.map_comm]
    exact tensorComponent_left (atPoint b N.coaction) l
      ((TensorProduct.comm ℂ I.V N.V) (f x))
  have hv : F v ∈ i.out.isotypic N.coaction := CompactType.map_mem_isotypic i.out F hF v.property
  change (CompactType.isotypicProjection hC hred N.coaction i (F v) : N.V) = F v
  classical
  simpa using (CompactType.isotypicProjection_restrict hC hred N.coaction i i ⟨F v, hv⟩)

/-- After restricting the exterior Lie algebra to its compact Lie
algebra, tensoring with the admissible exterior module preserves
injectives in the central pair category. Extend on each finite exterior
isotypic summand and assemble on the algebraic direct sum of the source. -/
theorem isInjective_productPairTensor_of_admissibleCompact
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hC : AlgebraicPointsSeparate K)
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hred : IsLinearlyReductive.{u} K)
    (integral : WithConv (K →ₗ[ℂ] ℂ))
    (hInt : CompactHecke.IsLeftIntegral integral) (hone : integral (1 : K) = 1)
    (hT : Function.Surjective T.inclusion) (I : PairModule.{u} P) (hI : I.IsInjective)
    (N : PairModule.{u} T) (hN : HasFiniteMultiplicities N.coaction) :
    (productPairTensor P T hAc I N).IsInjective := by
  classical
  let W := productPairTensor P T hAc I N
  intro X Y j f hj hjinj hf
  let S (i : J) := compactSummand T hC hT N i.out
  let N₀ (i : J) := (S i).asPairModule
  let j₀ (i : J) : N₀ i ⟶ N := ofMap (S i).inclusion (S i).inclusion_intertwines
  let p₀ (i : J) := compactSummandProjection T hC hred hT N i
  let W₀ (i : J) := productPairTensor P T hAc I (N₀ i)
  let f₀ (i : J) : X ⟶ W₀ i := ofMap f hf ≫ productPairTensorMap P T hAc (𝟙 I) (p₀ i)
  have hW (i : J) : (W₀ i).IsInjective := by
    letI : FiniteDimensional ℂ (N₀ i).V := by
      change FiniteDimensional ℂ (i.out.isotypic N.coaction)
      exact i.out.isotypic_finite N.coaction hC hN
    exact isInjective_productPairTensor_of_finiteCompact T hA hC hAc integral hInt hone hT I hI (N₀ i)
  let extensions (i : J) := hW i X Y j (linearMap (f₀ i)) hj hjinj (morphism_intertwines (f₀ i))
  let F (i : J) : Y.V →ₗ[ℂ] (W₀ i).V := Classical.choose (extensions i)
  have hF (i : J) : Y.Intertwines (W₀ i) (F i) := (Classical.choose_spec (extensions i)).1
  have hFj (i : J) : (F i).comp j = linearMap (f₀ i) :=
    (Classical.choose_spec (extensions i)).2
  let G (i : J) : Y ⟶ W := ofMap (F i) (hF i) ≫ productPairTensorMap P T hAc (𝟙 I) (j₀ i)
  let c := (rightPart T Y).coaction
  let H : Y.V →ₗ[ℂ] W.V :=
    CompactType.assembleIsotypic hC hred c (fun i ↦ (linearMap (G i)).comp (i.out.isotypic c).subtype)
  have hH (i : J) (v : i.out.isotypic c) : H v = linearMap (G i) v :=
    CompactType.assembleIsotypic_apply_coe hC hred c _ i v
  have hComm (a : Y.V →ₗ[ℂ] Y.V) (b : W.V →ₗ[ℂ] W.V)
      (ha : ∀ (i : J) (v : Y.V), v ∈ i.out.isotypic c → a v ∈ i.out.isotypic c)
      (hG : ∀ (i : J) v, linearMap (G i) (a v) = b (linearMap (G i) v)) (v : Y.V) :
      H (a v) = b (H v) := by
    have he : H.comp a = b.comp H := by
      apply CompactType.linearMap_ext_isotypic hC hred c
      intro i v
      change H (a v) = b (H v)
      rw [hH i ⟨a v, ha i v v.property⟩, hH i v]
      exact hG i v
    exact LinearMap.congr_fun he v
  have hL (x : g) (v : Y.V) : H (Y.action (x, 0) v) = W.action (x, 0) (H v) :=
    hComm (Y.action (x, 0)) (W.action (x, 0))
      (fun i _ hv ↦ centralLie_preserves_right_type T hC hA Y i.out x hv)
      (fun i v ↦ (morphism_intertwines (G i)).1 (x, 0) v) v
  have hK (a : productCoordinatePoints A) (v : Y.V) : H (firstAction T Y a v) = firstAction T W a (H v) :=
    hComm (firstAction T Y a) (firstAction T W a)
      (fun i _ hv ↦ centralPoint_preserves_right_type T hC hA Y i.out a hv)
      (fun i v ↦ (atPoint_intertwinesRestriction (AlgHom.id ℂ _) (morphism_intertwines (G i))
        ((productPoint A C) (a, 1)).ofConv v).symm) v
  have hE (b : productCoordinatePoints C) (v : Y.V) : H (secondAction T Y b v) = secondAction T W b (H v) :=
    hComm (secondAction T Y b) (secondAction T W b) (fun i _ hv ↦ right_type_point T Y i.out b hv)
      (fun i v ↦ (atPoint_intertwinesRestriction (AlgHom.id ℂ _) (morphism_intertwines (G i))
        ((productPoint A C) (1, b)).ofConv v).symm) v
  have hcol : H.rTensor K ∘ₗ (rightPart T Y).coact = (rightPart T W).coact ∘ₗ H := by
    exact rightPart_colinear_of_secondAction T hC H hE
  have hR := (intertwines_of_full_compact (P := T) (X := rightPart T Y) (Y := rightPart T W) hT H hcol).1
  have hi := productIntertwinesRestriction_of_factors T (AlgebraicPair.CompactRestriction.identity P)
    (Y := W) H hAc hL hR hK hE
  rw [productAlgebraicPair_restrictFirst_identity_coordinate] at hi
  refine ⟨H, hi, ?_⟩
  apply CompactType.linearMap_ext_isotypic hC hred (rightPart T X).coaction
  intro i v
  have hv : j v ∈ i.out.isotypic c :=
    CompactType.map_mem_isotypic i.out j (rightPart_colinear T hC j hj) v.property
  change H (j v) = f v
  rw [hH i ⟨j v, hv⟩]
  have he := LinearMap.congr_fun (hFj i) v
  change F i (j v) = (TensorProduct.map LinearMap.id (linearMap (p₀ i))) (f v) at he
  change (TensorProduct.map LinearMap.id (linearMap (j₀ i))) (F i (j v)) = f v
  rw [he, TensorProduct.map_map, LinearMap.id_comp]
  exact equality_on_rightType T hC hred hT hAc I N X f hf i v

end CompactSummands

section RestrictExteriorLie

variable {h₀ : Type u} [LieRing h₀] [LieAlgebra ℂ h₀]
  (T₀ : AlgebraicPair (ℂ ⊗[ℝ] C) h₀) (j : h₀ →ₗ⁅ℂ⁆ h)
  (hi : j.comp T₀.inclusion = T.inclusion)
  (ha : (j.toLinearMap.rTensor (ℂ ⊗[ℝ] C)).comp T₀.adjoint.coact =
    T.adjoint.coact.comp j.toLinearMap)
  (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))

local notation "jProd" => (LieHom.id : g →ₗ⁅ℂ⁆ g).prodMap j

private theorem restrictExteriorLie_inclusion
    (hi : j.comp T₀.inclusion = T.inclusion) :
    (jProd).comp (productAlgebraicPair P T₀).inclusion = (PP).inclusion := by
  apply LieHom.ext
  intro D
  apply Prod.ext
  · rfl
  · let q := coordinateTangentMap (A := ℂ ⊗[ℝ] C)
      (B := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (productCoordinateInr A C) D
    change j (T₀.inclusion q) = T.inclusion q
    exact DFunLike.congr_fun hi q

private theorem restrictExteriorLie_adjoint
    (ha : (j.toLinearMap.rTensor (ℂ ⊗[ℝ] C)).comp T₀.adjoint.coact =
      T.adjoint.coact.comp j.toLinearMap)
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C))) :
    ((jProd).toLinearMap.rTensor (ℂ ⊗[ℝ] (A ⊗[ℝ] C))).comp (productAlgebraicPair P T₀).adjoint.coact =
      (PP).adjoint.coact.comp (jProd).toLinearMap := by
  apply colinear_of_algebraicPoints (c := (productAlgebraicPair P T₀).adjoint)
    (d := (productAlgebraicPair P T).adjoint) hAc (jProd).toLinearMap
  intro p x
  change (jProd) (atPoint p (productAlgebraicPair P T₀).adjoint x) =
    atPoint p (productAlgebraicPair P T).adjoint ((jProd) x)
  rw [product_adjoint_atPoint P T₀ p x,
    product_adjoint_atPoint P T p ((jProd) x)]
  apply Prod.ext
  · rfl
  · exact (atPoint_natural (p.comp (productCoordinateInr A C).toAlgHom)
      j.toLinearMap ha x.2).symm

/-- Restrict only the exterior Lie action of a product pair. -/
def restrictExteriorLie : PairModule.{u} (PP) ⥤ PairModule.{u} (productAlgebraicPair P T₀) :=
  restrictLieFunctor (jProd) (restrictExteriorLie_inclusion T T₀ j hi)
    (restrictExteriorLie_adjoint T T₀ j ha hAc)

attribute [local implicit_reducible] restrictExteriorLie

private def restrictExteriorLie_product_obj_iso (M : PairModule.{u} P) (N : PairModule.{u} T) :
    (restrictExteriorLie T T₀ j hi ha hAc).obj (productPairTensor P T hAc M N) ≅
      productPairTensor P T₀ hAc M ((restrictLieFunctor j hi ha).obj N) := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ (M.V ⊗[ℂ] N.V)) ⟨?_, ?_⟩
  · intro ⟨x, y⟩ v
    have he : (productPairTensor P T hAc M N).action (x, j y) =
        (productPairTensor P T₀ hAc M ((restrictLieFunctor j hi ha).obj N)).action (x, y) := by
      apply TensorProduct.ext'
      intro v w
      change M.V at v
      change N.V at w
      rfl
    exact LinearMap.congr_fun he v
  · symm
    apply colinear_of_algebraicPoints hAc
    intro p v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul v w =>
      change M.V at v
      change N.V at w
      change atPoint p (productPairTensor P T hAc M N).coaction (v ⊗ₜ[ℂ] w) =
        atPoint p (productPairTensor P T₀ hAc M ((restrictLieFunctor j hi ha).obj N)).coaction (v ⊗ₜ[ℂ] w)
      rw [productPairTensor_atPoint P T hAc M N p v w,
        productPairTensor_atPoint P T₀ hAc M ((restrictLieFunctor j hi ha).obj N) p v w]
      rfl

/-- Tensoring with an admissible exterior coefficient preserves injectives
after restriction to the full exterior compact pair. -/
theorem productPairTensorRight_restrictExteriorLie_preservesInjectiveObjects
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] C))
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] C))
    (integral : WithConv ((ℂ ⊗[ℝ] C) →ₗ[ℂ] ℂ))
    (hInt : CompactHecke.IsLeftIntegral integral) (hone : integral (1 : ℂ ⊗[ℝ] C) = 1)
    (hT₀ : Function.Surjective T₀.inclusion) (N : PairModule.{u} T)
    (hN : HasFiniteMultiplicities N.coaction) :
    (productPairTensorRight P T hAc N ⋙ restrictExteriorLie T T₀ j hi ha hAc).PreservesInjectiveObjects := by
  constructor
  intro I hI
  letI : Injective I := hI
  have hInj := isInjective_of_categoricalInjective (I := I)
  have hProd := categoricalInjective (isInjective_productPairTensor_of_admissibleCompact
    T₀ hA hC hAc hred integral hInt hone hT₀ I hInj ((restrictLieFunctor j hi ha).obj N) hN)
  exact Injective.of_iso (restrictExteriorLie_product_obj_iso T T₀ j hi ha hAc I N).symm hProd

/-- The derived product comparison for a fixed admissible exterior
module. The restriction to the full compact exterior Lie algebra is
performed on both pairs using the original compact coordinate maps. -/
def zuckermanDerivedProductCompactIsoObj
    (hj : Function.Injective j) (hT₀ : Function.Surjective T₀.inclusion)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] C))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] C))
    (integral : WithConv ((ℂ ⊗[ℝ] C) →ₗ[ℂ] ℂ))
    (hInt : CompactHecke.IsLeftIntegral integral) (hone : integral (1 : ℂ ⊗[ℝ] C) = 1)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hPP : EnvelopingCoaction.PreservesBracket (PP).adjoint)
    (hQQ : EnvelopingCoaction.PreservesBracket (QQ).adjoint)
    (dp : ∀ (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A ⊗[ℝ] C))) (x : g × h),
      LinearMap.tensorComponent (tangentFunctional _ D) ((PP).adjoint.coact x) = ⁅(PP).inclusion D, x⁆)
    (dq : ∀ (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (B ⊗[ℝ] C))) (x : g × h),
      LinearMap.tensorComponent (tangentFunctional _ D) ((QQ).adjoint.coact x) = ⁅(QQ).inclusion D, x⁆)
    (N : PairModule.{u} T) (hN : HasFiniteMultiplicities N.coaction)
    (Y : PairModule.{u} Q) (n : ℕ) :
    productPairTensor P T hAc ((zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n).obj Y) N ≅
      (zuckermanDerived hPP hQQ (rr).coordinate.toCoalgHom.toLinearMap n).obj
        (productPairTensor Q T hBc Y N) := by
  let _ : Module.Free ℂ (ℂ ⊗[ℝ] (A ⊗[ℝ] C)) := Module.Free.of_divisionRing ..
  let _ : Module.Flat ℂ (ℂ ⊗[ℝ] (A ⊗[ℝ] C)) := Module.Flat.of_free
  let _ : Module.Free ℂ (ℂ ⊗[ℝ] (B ⊗[ℝ] C)) := Module.Free.of_divisionRing ..
  let _ : Module.Flat ℂ (ℂ ⊗[ℝ] (B ⊗[ℝ] C)) := Module.Flat.of_free
  let k := (jProd)
  have hk : Function.Injective k := fun x y he ↦
    Prod.ext (congrArg (Prod.fst : g × h → g) he)
      (hj (congrArg (Prod.snd : g × h → h) he))
  let H := k.range
  let P₀ := productAlgebraicPair P T₀
  let Q₀ := productAlgebraicPair Q T₀
  let PH := RationalInduction.lieRangePair (A := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) k hk P₀
  let QH := RationalInduction.lieRangePair (A := ℂ ⊗[ℝ] (B ⊗[ℝ] C)) k hk Q₀
  let s := RationalInduction.lieRangeCompactRestriction
    (A := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (B := ℂ ⊗[ℝ] (B ⊗[ℝ] C))
    k hk (productAlgebraicPair_restrictFirst P T₀ r)
  have iP := restrictExteriorLie_inclusion (P := P) T T₀ j hi
  have iQ := restrictExteriorLie_inclusion (P := Q) T T₀ j hi
  have aP := restrictExteriorLie_adjoint (P := P) T T₀ j ha hAc
  have aQ := restrictExteriorLie_adjoint (P := Q) T T₀ j ha hBc
  run_tac do
    let applyRangeProof (name : Lean.Name) (prefixSource : String) (hypothesis : Lean.Name) :
        Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
      let prefixSyntax ← match Lean.Parser.runParserCategory (← Lean.getEnv) `term prefixSource with
        | .ok stx => pure stx
        | .error message => throwError message
      let comparison ← Lean.Elab.Tactic.elabTerm prefixSyntax none
      let hypothesisTerm := (← Lean.Meta.getLocalDeclFromUserName hypothesis).toExpr
      let (_, goal) ← (← Lean.Elab.Tactic.getMainGoal).note name (Lean.mkApp comparison hypothesisTerm)
      Lean.Elab.Tactic.replaceMainGoal [goal]
    applyRangeProof `ihP
      "RationalInduction.lieRangePair_inclusion (g := Prod g h) (h := Prod g h₀) (A := TensorProduct Real Complex (TensorProduct Real A C)) (P := productAlgebraicPair P T) (P₀ := P₀) k hk" `iP
    applyRangeProof `ihQ
      "RationalInduction.lieRangePair_inclusion (g := Prod g h) (h := Prod g h₀) (A := TensorProduct Real Complex (TensorProduct Real B C)) (P := productAlgebraicPair Q T) (P₀ := Q₀) k hk" `iQ
    applyRangeProof `ahP
      "RationalInduction.lieRangePair_adjoint (g := Prod g h) (h := Prod g h₀) (A := TensorProduct Real Complex (TensorProduct Real A C)) (P := productAlgebraicPair P T) (P₀ := P₀) k hk" `aP
    applyRangeProof `ahQ
      "RationalInduction.lieRangePair_adjoint (g := Prod g h) (h := Prod g h₀) (A := TensorProduct Real Complex (TensorProduct Real B C)) (P := productAlgebraicPair Q T) (P₀ := Q₀) k hk" `aQ
  let R := restrictLieFunctor (P := PP) (Q := PH) H.incl ihP ahP
  let S := restrictLieFunctor (P := QQ) (Q := QH) H.incl ihQ ahQ
  have hPH : EnvelopingCoaction.PreservesBracket PH.adjoint :=
    EnvelopingCoaction.preservesBracket_of_injective PH.adjoint (PP).adjoint
      hPP H.incl Subtype.val_injective ahP
  have hQH : EnvelopingCoaction.PreservesBracket QH.adjoint :=
    EnvelopingCoaction.preservesBracket_of_injective QH.adjoint (QQ).adjoint
      hQQ H.incl Subtype.val_injective ahQ
  letI : R.PreservesHomology := RationalInduction.restrictLie_preservesHomology H (PP) PH hPP ahP ihP dp
  letI : S.PreservesHomology := RationalInduction.restrictLie_preservesHomology H (QQ) QH hQQ ahQ ihQ dq
  letI : S.PreservesInjectiveObjects :=
    RationalInduction.restrictLie_preservesInjectiveObjects H (QQ) QH hQQ ahQ ihQ dq
  letI := productPairTensorRight_restrictExteriorLie_preservesInjectiveObjects (P := Q)
    T T₀ j hi ha hBc hB hC hred integral hInt hone hT₀ N hN
  letI : (productPairTensorRight Q T hBc N ⋙ S).PreservesInjectiveObjects := {
    injective_obj {I} hI := by
      letI : Injective I := hI
      let V := productPairTensor Q T hBc I N
      change Injective (S.obj V)
      have hR : Injective ((restrictLieFunctor (P := QQ) (Q := Q₀) k iQ aQ).obj V) :=
        Functor.PreservesInjectiveObjects.injective_obj
          (F := productPairTensorRight Q T hBc N ⋙ restrictExteriorLie T T₀ j hi ha hBc) hI
      let E := RationalInduction.lieRangePairEquivalence (A := ℂ ⊗[ℝ] (B ⊗[ℝ] C)) k hk Q₀ hBc
      have hE := Functor.PreservesInjectiveObjects.injective_obj (F := E.inverse) hR
      run_tac Lean.Elab.Tactic.withMainContext do
        let prefixSyntax ← match Lean.Parser.runParserCategory (← Lean.getEnv) `term
            "RationalInduction.restrictLieRangeObjIso (g := Prod g h) (h := Prod g h₀) (A := TensorProduct Real Complex (TensorProduct Real B C)) (P := productAlgebraicPair Q T) (P₀ := Q₀) k hk" with
          | .ok stx => pure stx
          | .error message => throwError message
        let comparisonHead ← Lean.Elab.Tactic.elabTerm prefixSyntax none
        let args ← #[`iQ, `aQ, `hBc, `V].mapM fun name => do
          pure (← Lean.Meta.getLocalDeclFromUserName name).toExpr
        let (_, goal) ← (← Lean.Elab.Tactic.getMainGoal).note `rangeIso
          (Lean.mkAppN comparisonHead args)
        Lean.Elab.Tactic.replaceMainGoal [goal]
        Lean.Elab.Tactic.withMainContext do
          let rangeIso := (← Lean.Meta.getLocalDeclFromUserName `rangeIso).toExpr
          let reverse ← Lean.Meta.mkAppM ``CategoryTheory.Iso.symm #[rangeIso]
          let transfer ← Lean.Meta.mkAppM ``CategoryTheory.Injective.of_iso #[reverse]
          let hE := (← Lean.Meta.getLocalDeclFromUserName `hE).toExpr
          Lean.Elab.Tactic.closeMainGoal `exact (Lean.mkApp transfer hE)
  }
  let ξ := RationalInduction.zuckermanLieRestrictionIso H (rr) s rfl hBc hPP hQQ ahP ahQ ihP ihQ dp dq hPH
  exact zuckermanDerivedProductIsoObj T r hA hB hAc hBc hP hQ hPP hQQ N R S ξ Y n

end RestrictExteriorLie

section CompactPairEquivalence

variable {A B A' B' g g' : Type u}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing A'] [HopfAlgebra ℂ A'] [CommRing B'] [HopfAlgebra ℂ B']
  [LieRing g] [LieAlgebra ℂ g] [LieRing g'] [LieAlgebra ℂ g']
  {P : AlgebraicPair A g} {Q : AlgebraicPair B g}
  {P' : AlgebraicPair A' g'} {Q' : AlgebraicPair B' g'}

/-- Changing the coordinates of both pairs in a compact restriction
square commutes with every right derived Zuckerman functor. -/
def zuckermanDerivedIsoOfPairEquivalences
    (r : AlgebraicPair.CompactRestriction P Q) (s : AlgebraicPair.CompactRestriction P' Q')
    (F : PairModule.{u} P ≌ PairModule.{u} P')
    (T : PairModule.{u} Q ≌ PairModule.{u} Q')
    (hr : F.functor ⋙ restrictCompactFunctor s ≅ restrictCompactFunctor r ⋙ T.functor)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hP' : EnvelopingCoaction.PreservesBracket P'.adjoint)
    (hQ' : EnvelopingCoaction.PreservesBracket Q'.adjoint) (n : ℕ) :
    zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n ⋙ F.functor ≅
      T.functor ⋙ zuckermanDerived hP' hQ' s.coordinate.toCoalgHom.toLinearMap n := by
  letI := enoughInjectives hQ
  letI := enoughInjectives hQ'
  letI : F.functor.Additive := F.functor.additive_of_preserves_binary_products
  letI : T.functor.Additive := T.functor.additive_of_preserves_binary_products
  letI : F.functor.PreservesHomology := F.functor.preservesHomology_of_preservesEpis_and_kernels
  letI : T.functor.PreservesHomology := T.functor.preservesHomology_of_preservesEpis_and_kernels
  let L := restrictCompactFunctor r
  let L' := restrictCompactFunctor s
  let h : F.inverse ⋙ L ≅ L' ⋙ T.inverse := calc
    F.inverse ⋙ L ≅ (F.inverse ⋙ L) ⋙ 𝟭 (PairModule Q) :=
      (Functor.rightUnitor (F.inverse ⋙ L)).symm
    _ ≅ (F.inverse ⋙ L) ⋙ (T.functor ⋙ T.inverse) :=
      Functor.isoWhiskerLeft (F.inverse ⋙ L) T.unitIso
    _ ≅ ((F.inverse ⋙ L) ⋙ T.functor) ⋙ T.inverse :=
      (Functor.associator (F.inverse ⋙ L) T.functor T.inverse).symm
    _ ≅ (F.inverse ⋙ (L ⋙ T.functor)) ⋙ T.inverse :=
      Functor.isoWhiskerRight (Functor.associator F.inverse L T.functor) T.inverse
    _ ≅ (F.inverse ⋙ (F.functor ⋙ L')) ⋙ T.inverse :=
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft F.inverse hr.symm) T.inverse
    _ ≅ ((F.inverse ⋙ F.functor) ⋙ L') ⋙ T.inverse :=
      Functor.isoWhiskerRight (Functor.associator F.inverse F.functor L').symm T.inverse
    _ ≅ (𝟭 (PairModule P') ⋙ L') ⋙ T.inverse :=
      Functor.isoWhiskerRight (Functor.isoWhiskerRight F.counitIso L') T.inverse
    _ ≅ L' ⋙ T.inverse := Functor.isoWhiskerRight (Functor.leftUnitor L') T.inverse
  let a := F.symm.toAdjunction.comp (restrictCompactZuckermanAdjunction r hP)
  let b := (restrictCompactZuckermanAdjunction s hP').comp T.symm.toAdjunction
  exact RightDerived.projectionIso _ F.functor T.functor ((a.ofNatIsoLeft h).rightAdjointUniq b) n

end CompactPairEquivalence

end ClassicalFPP.PairModule
