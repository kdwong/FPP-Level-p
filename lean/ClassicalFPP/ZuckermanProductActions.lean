import ClassicalFPP.ProductRestrictionPoints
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

namespace ProductZuckerman

theorem evaluated_point_mul {D V : Type*} [CommRing D] [Bialgebra ℂ D]
    [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ D V)
    (p q : WithConv (D →ₐ[ℂ] ℂ)) (v : V) :
    atPoint (p * q).ofConv c v = atPoint p.ofConv c (atPoint q.ofConv c v) := by
  let _ := c
  have h := (CompactHecke.comoduleAction (C := D) V).map_mul
    (toConv p.ofConv.toLinearMap) (toConv q.ofConv.toLinearMap)
  rw [← AlgHom.toLinearMap_convMul] at h
  exact LinearMap.congr_fun h v

theorem evaluated_point_action {D k : Type*} [CommRing D] [Bialgebra ℂ D]
    [LieRing k] [LieAlgebra ℂ k] {S : GKCoordinates D k} [S.Presentation]
    (Y : Representations S) (p : D →ₐ[ℂ] ℂ) (x : k) (v : Y.V) :
    atPoint p Y.coaction (Y.action x v) =
      Y.action (atPoint p S.adjoint x) (atPoint p Y.coaction v) := by
  let _ := Y.coaction
  let _ := S.adjoint
  let _ := tensor ℂ D k Y.V
  obtain ⟨f, hf⟩ := Y.covariance
  have he := atPoint_natural p f.toLinearMap f.map_coact (x ⊗ₜ[ℂ] v)
  rw [atPoint_tensor p S.adjoint Y.coaction] at he
  simpa only [hf, TensorProduct.lift.tmul, LieHom.coe_toLinearMap] using he

abbrev productCoordinatePoints (D : Type u) [CommRing D] [HopfAlgebra ℝ D] :=
  WithConv ((ℂ ⊗[ℝ] D) →ₐ[ℂ] ℂ)

@[instance_reducible] def productCoordinatePointGroup (D : Type u) [CommRing D] [HopfAlgebra ℝ D] :
    Group (productCoordinatePoints D) :=
  AlgHom.convGroup (R := ℂ) (A := ℂ ⊗[ℝ] D) (C := ℂ)

attribute [local instance] productCoordinatePointGroup

abbrev productPoint (D C : Type u) [CommRing D] [HopfAlgebra ℝ D]
    [CommRing C] [HopfAlgebra ℝ C] :=
  productPointHom D C (G := productCoordinatePoints D) (H := productCoordinatePoints C)
    (MonoidHom.id (productCoordinatePoints D)) (MonoidHom.id (productCoordinatePoints C))

abbrev firstAction {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : GKCoordinates (ℂ ⊗[ℝ] D) g} [S.Presentation] (X : Representations.{u} (productPairCoordinates S T)) (a : productCoordinatePoints D) :=
  atPoint ((productPoint D C) (a, 1)).ofConv X.coaction

abbrev secondAction {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : GKCoordinates (ℂ ⊗[ℝ] D) g} [S.Presentation] (X : Representations.{u} (productPairCoordinates S T)) (a : productCoordinatePoints C) :=
  atPoint ((productPoint D C) (1, a)).ofConv X.coaction

abbrev leftPart {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : GKCoordinates (ℂ ⊗[ℝ] D) g} [S.Presentation] (X : Representations.{u} (productPairCoordinates S T)) :=
  leftProductPairRestriction (C := ℂ ⊗[ℝ] (D ⊗[ℝ] C)) (D := ℂ ⊗[ℝ] D)
    (P := productPairCoordinates S T) S (productPairCoordinates_leftRestriction S T) X

set_option maxHeartbeats 125000 in
theorem leftPart_atPoint {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : GKCoordinates (ℂ ⊗[ℝ] D) g} [S.Presentation] (X : Representations.{u} (productPairCoordinates S T)) (a : productCoordinatePoints D)
    (v : X.V) : atPoint a.ofConv (leftPart T X).coaction v = firstAction T X a v := by
  have e := leftProductPairRestriction_atPoint (D := ℂ ⊗[ℝ] D)
    (F := ℂ ⊗[ℝ] (D ⊗[ℝ] C)) (g₀ := g) (h₀ := h)
    (T₀ := productPairCoordinates S T) S (productPairCoordinates_leftRestriction S T)
    X a.ofConv v
  have ep : (productPairCoordinates_leftRestriction S T).coordinate =
      productCoordinateFst D C := rfl
  rw [ep] at e
  have hp := productPointHom_comp_fst D C (MonoidHom.id (productCoordinatePoints D))
    (MonoidHom.id (productCoordinatePoints C)) a
  change a.ofConv.comp (productCoordinateFst D C).toAlgHom =
      ((productPoint D C) (a,1)).ofConv at hp
  rw [hp] at e
  exact e

theorem restriction_point (a : productCoordinatePoints B) (b : productCoordinatePoints C) :
    ((productPoint B C) (a, b)).ofConv.comp (rr).coordinate.toAlgHom =
      ((productPoint A C) (toConv (a.ofConv.comp r.coordinate.toAlgHom), b)).ofConv := by
  apply WithConv.toConv_injective
  apply (productPointEquiv A C).injective
  apply Prod.ext <;> apply WithConv.ext
  · rw [productPointHom_equiv, productPointEquiv_fst]
    change (((productPoint B C) (a, b)).ofConv.comp
      ((rr).coordinate.comp (productCoordinateInl A C)).toAlgHom) = _
    rw [productPairCoordinates_restrictFirst_coordinate, productCoordinateLift_inl]
    change ((((productPoint B C) (a, b)).ofConv.comp (productCoordinateInl B C).toAlgHom).comp
      r.coordinate.toAlgHom) = _
    rw [productPointHom_comp_inl]
    rfl
  · rw [productPointHom_equiv, productPointEquiv_snd]
    change ((productPoint B C) (a, b)).ofConv.comp
      ((rr).coordinate.comp (productCoordinateInr A C)).toAlgHom = _
    rw [productPairCoordinates_restrictFirst_coordinate, productCoordinateLift_inr, productPointHom_comp_inr]

theorem atPoint_intertwinesRestriction
    {D D' k : Type u} [CommRing D] [Bialgebra ℂ D] [CommRing D'] [Bialgebra ℂ D']
    [LieRing k] [LieAlgebra ℂ k] {S : GKCoordinates D k} [S.Presentation] {S' : GKCoordinates D' k} [S'.Presentation]
    {X : Representations.{u} S} {Y : Representations.{u} S'} (p : D →ₐ[ℂ] D')
    {f : X.V →ₗ[ℂ] Y.V}
    (hf : IntertwinesRestriction LieHom.id p.toLinearMap X Y f) (a : D' →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint a Y.coaction (f v) = f (atPoint (a.comp p) X.coaction v) := by
  change LinearMap.tensorComponent a.toLinearMap ((Y.coact.comp f) v) = _
  rw [hf.2, LinearMap.comp_apply, LinearMap.tensorComponent_map]
  rfl

theorem tensor_action_left {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : GKCoordinates (ℂ ⊗[ℝ] D) g} [S.Presentation] (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (D ⊗[ℝ] C)))
    (M : Representations.{u} S) (N : Representations.{u} T) (x : g) (v : M.V ⊗[ℂ] N.V) :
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

theorem tensor_action_right {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : GKCoordinates (ℂ ⊗[ℝ] D) g} [S.Presentation] (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (D ⊗[ℝ] C)))
    (M : Representations.{u} S) (N : Representations.{u} T) (x : h) (v : M.V ⊗[ℂ] N.V) :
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

theorem tensor_atPoint_first {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : GKCoordinates (ℂ ⊗[ℝ] D) g} [S.Presentation] (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (D ⊗[ℝ] C)))
    (M : Representations.{u} S) (N : Representations.{u} T) (a : productCoordinatePoints D) (v : M.V ⊗[ℂ] N.V) :
    firstAction T (productPairTensor S T hD M N) a v = (atPoint a.ofConv M.coaction).rTensor N.V v := by
  induction v using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul v w =>
    rw [productPairTensor_atPoint, productPointHom_comp_inl, productPointHom_comp_inr]
    simp [atPoint_convOne]

theorem tensor_atPoint_second {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : GKCoordinates (ℂ ⊗[ℝ] D) g} [S.Presentation] (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (D ⊗[ℝ] C)))
    (M : Representations.{u} S) (N : Representations.{u} T) (a : productCoordinatePoints C) (v : M.V ⊗[ℂ] N.V) :
    secondAction T (productPairTensor S T hD M N) a v = (atPoint a.ofConv N.coaction).lTensor M.V v := by
  induction v using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul v w =>
    rw [productPairTensor_atPoint, productPointHom_comp_inl, productPointHom_comp_inr]
    simp [atPoint_convOne]

theorem tensorComponent_left {U V : Type u} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (a : U →ₗ[ℂ] U) (l : Module.Dual ℂ V) (z : U ⊗[ℂ] V) :
    LinearMap.tensorComponent l (a.rTensor V z) = a (LinearMap.tensorComponent l z) := by
  simp only [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]

theorem tensorComponent_right {U V : Type u} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (a : V →ₗ[ℂ] V) (l : Module.Dual ℂ V) (z : U ⊗[ℂ] V) :
    LinearMap.tensorComponent l (a.lTensor U z) = LinearMap.tensorComponent (l.comp a) z := by
  simp only [LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]

theorem point_action_factor {D : Type u} [CommRing D] [HopfAlgebra ℝ D]
    {S : GKCoordinates (ℂ ⊗[ℝ] D) g} [S.Presentation] (X : Representations.{u} (productPairCoordinates S T))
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


end ProductZuckerman

end ClassicalFPP.Representations
