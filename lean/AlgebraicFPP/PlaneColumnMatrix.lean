import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpecialOnto
import ClassicalFPP.ConnectedBilinearMap
import AlgebraicFPP.RationalMatrixBasis
import AlgebraicFPP.RationalMatrixColumns

/-! Matrices of the compact action in fixed coordinates. -/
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

def array : (G) →* (M) :=
  LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp (pointRepresentation c)

theorem array_apply (p : G) (x : I → ℂ) :
    array c p *ᵥ x = atPoint p.ofConv c x := by
  change (LinearMap.toMatrix' (atPoint p.ofConv c)) *ᵥ x = _
  rw [LinearMap.toMatrix'_mulVec]

def deriv : (𝔞) →ₗ⁅ℂ⁆ (M) :=
  letI := c
  LinearMap.toMatrixAlgEquiv'.toLieEquiv.toLieHom.comp (lieAction (B := A) (I → ℂ))

theorem deriv_apply (D : 𝔞) (x : I → ℂ) : letI := c
    deriv c D *ᵥ x = lieAction (I → ℂ) D x := by
  let := c
  change (LinearMap.toMatrix' (lieAction (I → ℂ) D)) *ᵥ x = _
  rw [LinearMap.toMatrix'_mulVec]

theorem array_entry (p : G) (i j : I) : letI := c
    array c p i j = p.ofConv (TauCeti.Comodule.coefficientMatrix (C := A)
      (Pi.basisFun ℂ I) i j) := by
  let := c
  rw [TauCeti.Comodule.coefficientMatrix_apply, matrixCoefficient_atPoint]
  simp only [Basis.coord_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  have he := congrFun (array_apply c p (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using he

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (hs : AlgebraicPointsSeparate A) (hc : ∀ x : A, x*x = x → x = 0 ∨ x = 1)

include hs hc in
theorem intertwine (d : TauCeti.Comodule ℂ A (J → ℂ)) (E : Matrix J I ℂ)
    (ht : ∀ D, deriv d D * E = E * deriv c D) (p : G) :
    array d p * E = E * array c p := by
  let := c
  let := d
  have h (D : 𝔞) (x : I → ℂ) :
      E *ᵥ lieAction (I → ℂ) D x = lieAction (J → ℂ) D (E *ᵥ x) := by
    rw [←deriv_apply c,←deriv_apply d,mulVec_mulVec,mulVec_mulVec,ht]
  have h' := colinear_of_lieIntertwining_of_connected hs hc (Matrix.mulVecLin E) h
  apply (Matrix.toLin' (R := ℂ)).injective
  apply LinearMap.ext
  intro v
  change (array d p * E) *ᵥ v = (E * array c p) *ᵥ v
  rw [←mulVec_mulVec,←mulVec_mulVec,array_apply,array_apply]
  exact (atPoint_natural p.ofConv (Matrix.mulVecLin E) h' v)

#print axioms intertwine
end ClassicalFPP.OrdinaryGrading.PlaneRotation
