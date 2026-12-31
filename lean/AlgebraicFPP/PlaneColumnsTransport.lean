import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneColumnMatrix
import AlgebraicFPP.RationalMatrixBasis
import AlgebraicFPP.PlaneMatrixAdjoint

/-! Defining coordinates in an orthonormal basis and the corresponding adjoint action. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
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

namespace PlaneRotation
open RationalComodule CompactFactor TauCeti.Comodule
variable {J V A : Type} [Fintype J] [DecidableEq J]
    [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) (b : Basis J ℂ V)

theorem transport_apply {U W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] (a : TauCeti.Comodule ℂ A U) (e : W ≃ₗ[ℂ] U)
    (D : AlgebraicGroupLieAlgebra ℂ A) (x : W) :
    e (letI := transport a e; lieAction W D x) = (letI := a; lieAction U D (e x)) := by
  letI := a
  letI := transport a e
  exact (differential_natural D (transportHom a e) x).symm

theorem change_basis (U N : Matrix J J ℂ)
    (hu : U * N = 1) (hn : N * U = 1)
    (L : AlgebraicGroupLieAlgebra ℂ A → Matrix J J ℂ)
    (h : letI := c
      ∀ D, LinearMap.toMatrix b b (lieAction (B := A) V D) = N * L D * U) :
    ∃ d : TauCeti.Comodule ℂ A (J → ℂ), ∀ D, deriv d D = L D := by
  let := c
  obtain ⟨a,ha⟩ := comodule_in_basis c b
  let e : (J → ℂ) ≃ₗ[ℂ] (J → ℂ) :=
    { toLinearMap := N.mulVecLin
      invFun := U.mulVec
      left_inv := fun x ↦ by
        change U *ᵥ (N *ᵥ x) = _
        rw [mulVec_mulVec,hu,one_mulVec]
      right_inv := fun x ↦ by
        change N *ᵥ (U *ᵥ x) = _
        rw [mulVec_mulVec,hn,one_mulVec] }
  let d := transport a e
  refine ⟨d,fun D ↦ ?_⟩
  apply (Matrix.toLin' (R := ℂ)).injective
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply]
  apply e.injective
  have hx := transport_apply a e D x
  refine (congrArg e (deriv_apply d D x)).trans (hx.trans ?_)
  change (letI := a; lieAction (J → ℂ) D (e x)) = _
  rw [ha,h,Matrix.toLin'_apply]
  change (N * L D * U) *ᵥ (N *ᵥ x) = N *ᵥ (L D *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,hu,Matrix.mul_one]

#print axioms change_basis
end PlaneRotation
end ClassicalFPP.OrdinaryGrading
