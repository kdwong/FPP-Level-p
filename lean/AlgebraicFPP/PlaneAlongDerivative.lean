import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpreadMatrix
import AlgebraicFPP.PlaneSubcolumns

/-! Differentiating the two simultaneous rows and the complementary fixed space. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}

namespace PairedFrame
variable (P : PairedFrame Q ι)



open PlaneRotation RationalComodule TauCeti.Comodule
variable {A : Type} [CommRing A] [HopfAlgebra ℂ A] (hs : AlgebraicPointsSeparate A)
    (c : TauCeti.Comodule ℂ A (J → ℂ)) (d : TauCeti.Comodule ℂ A (ι → ℂ))
local notation "Gp" => WithConv (A →ₐ[ℂ] ℂ)

include hs in
theorem column_derivative (L : Matrix J ι ℂ)
    (h : ∀ p : Gp, array c p * L = L * array d p)
    (D : AlgebraicGroupLieAlgebra ℂ A) : deriv c D * L = L * deriv d D := by
  let := c
  let := d
  have h₀ (p : A →ₐ[ℂ] ℂ) (v : ι → ℂ) : L.mulVecLin (atPoint p d v) = atPoint p c (L.mulVecLin v) := by
    rw [← array_apply d (WithConv.toConv p),← array_apply c (WithConv.toConv p)]
    change L *ᵥ (array d _ *ᵥ v) = array c _ *ᵥ (L *ᵥ v)
    rw [mulVec_mulVec,mulVec_mulVec,h]
  let f : TauCeti.Comodule.Hom ℂ A (ι → ℂ) (J → ℂ) :=
    ⟨_,colinear_of_separatingPoints _ hs L.mulVecLin h₀⟩
  apply (Matrix.toLin' (R := ℂ)).injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply,←mulVec_mulVec,←mulVec_mulVec,deriv_apply,deriv_apply]
  exact differential_natural D f v

include hs in
theorem derivative_of_along
    (h : ∀ p : Gp, array c p = P.along (array d p))
    (D : AlgebraicGroupLieAlgebra ℂ A) : deriv c D = P.spread (deriv d D) := by
  have he := column_derivative hs c d P.E (fun p ↦ by rw [h,P.alongE]) D
  have ht := column_derivative hs c d P.T (fun p ↦ by rw [h,P.alongT]) D
  let t : TauCeti.Comodule ℂ A (J → ℂ) := TauCeti.Comodule.trivial
  have hd : deriv t D = 0 := by
    apply (Matrix.toLin' (R := ℂ)).injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply,deriv_apply,map_zero,LinearMap.zero_apply]
    change LinearMap.tensorComponent (tangentFunctional A D) (x ⊗ₜ[ℂ] (1 : A)) = 0
    have h₁ : tangentFunctional A D 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = 0
      rw [D.val.map_one_eq_zero,map_zero]
    rw [LinearMap.tensorComponent_tmul,h₁,zero_smul]
  have hp (p : Gp) : array t p = 1 := by
    apply (Matrix.toLin' (R := ℂ)).injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply,array_apply,Matrix.toLin'_apply,Matrix.one_mulVec]
    change LinearMap.tensorComponent p.ofConv.toLinearMap (x ⊗ₜ[ℂ] (1 : A)) = _
    simp
  have hz := column_derivative hs c t (1-P.spread 1) (fun p ↦ by
    rw [h,hp,Matrix.mul_one,P.along_eq,Matrix.add_mul,P.spread_complement,zero_add,
      Matrix.sub_mul,P.spread_complement,Matrix.one_mul,sub_zero]) D
  rw [hd,Matrix.mul_zero,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hz
  rw [hz,spread,Matrix.mul_one,Matrix.mul_one,Matrix.mul_add,←Matrix.mul_assoc,
    ←Matrix.mul_assoc (deriv c D),he,ht,spread]

#print axioms derivative_of_along
end PairedFrame
end ClassicalFPP.OrdinaryGrading
