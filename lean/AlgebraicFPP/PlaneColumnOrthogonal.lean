import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneColumnMatrix
import AlgebraicFPP.PlaneRowDeterminant

/-! Orthogonality and the determinant in a connected group. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PlaneRotation
open RationalComodule Matrix WithConv
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    (c : TauCeti.Comodule ℂ A (I → ℂ))
local notation "G" => WithConv (A →ₐ[ℂ] ℂ)
local notation "𝔞" => AlgebraicGroupLieAlgebra ℂ A
local notation "M" => Matrix I I ℂ

variable (hs : AlgebraicPointsSeparate A) (hc : ∀ x : A, x*x = x → x = 0 ∨ x = 1)
include hs hc in
theorem fixed_sign (f : A) (h : ∀ p : G, p.ofConv f * p.ofConv f = 1)
    (h₁ : (1 : G).ofConv f = 1) (p : G) : p.ofConv f = 1 := by
  have he : f*f = 1 := hs _ _ fun q ↦ by rw [map_mul,map_one]; exact h (toConv q)
  let := isDomain_of_connected_algebraicPointsSeparate hs hc
  have hn : f+1 ≠ 0 := by
    intro hz
    have e := congrArg (1 : G).ofConv hz
    rw [map_add,h₁,map_one,map_zero] at e
    norm_num at e
  have hx : f = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp (show (f-1)*(f+1) = 0 by
    rw [sub_mul,mul_add,he,mul_one,one_mul]; abel)).resolve_right hn
  rw [hx,map_one]

include hs hc in
theorem det_one (ho : ∀ p, (array c p)ᵀ * array c p = 1)
    (p : G) : det (array c p) = 1 := by
  let := c
  let f := (TauCeti.Comodule.coefficientMatrix (C := A) (Pi.basisFun ℂ I)).det
  have he (q : G) : q.ofConv f = (array c q).det := by
    unfold f
    rw [AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ (array_entry c q i j).symm)
  rw [←he]
  apply fixed_sign hs hc f
  · intro q
    rw [he]
    simpa only [det_mul,det_transpose,Matrix.det_one] using congrArg Matrix.det (ho q)
  · rw [he,map_one,Matrix.det_one]

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]

include hs hc in
theorem orthogonal (hd : ∀ D, (deriv c D)ᵀ = -deriv c D) (p : G) :
    (array c p)ᵀ * array c p = 1 := by
  let := c
  let B := (dotProductEquiv ℂ I).toLinearMap
  let d : TauCeti.Comodule ℂ A ℂ := TauCeti.Comodule.trivial
  have h (D : 𝔞) (x y : I → ℂ) :
      B (lieAction (I → ℂ) D x) y + B x (lieAction (I → ℂ) D y) =
        LinearMap.tensorComponent (tangentFunctional A D) (d.coact (B x y)) := by
    change _ + _ = LinearMap.tensorComponent (tangentFunctional A D) ((B x y) ⊗ₜ[ℂ] (1 : A))
    have h₁ : tangentFunctional A D 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = 0
      rw [D.val.map_one_eq_zero, map_zero]
    rw [LinearMap.tensorComponent_tmul,h₁,zero_smul,←deriv_apply c,←deriv_apply c]
    change (deriv c D *ᵥ x) ⬝ᵥ y + x ⬝ᵥ (deriv c D *ᵥ y) = 0
    rw [←dotProduct_transpose_mulVec,hd,neg_mulVec,dotProduct_neg,dotProduct_comm y,add_neg_cancel]
  have he (x y : I → ℂ) : (array c p *ᵥ x) ⬝ᵥ (array c p *ᵥ y) = x ⬝ᵥ y := by
    rw [array_apply,array_apply]
    refine (bilinear_equivariant_of_connected hs hc c c d B h p.ofConv x y).trans ?_
    change LinearMap.tensorComponent p.ofConv.toLinearMap ((x ⬝ᵥ y) ⊗ₜ[ℂ] (1:A)) = _
    simp
  ext i j
  have e := he (Pi.single j 1) (Pi.single i 1)
  rw [←dotProduct_transpose_mulVec,mulVec_mulVec] at e
  simpa [Pi.single_apply,Matrix.one_apply,eq_comm] using e

#print axioms orthogonal
#print axioms det_one
end ClassicalFPP.OrdinaryGrading.PlaneRotation
