import SharedGK.Modules.Basic
import AlgebraicFPP.RationalRowMatrices
import AlgebraicFPP.PlaneColumnsTransport
import AlgebraicFPP.IntegralFlagRotationsFix

/-! Defining action on a coordinate subspace preserved by the compact Lie algebra. -/
noncomputable section
open Module Matrix Langlands.RealCoveringGroups
  Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.RowRotation
open RationalComodule CompactFactor PlaneRotation TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A I J V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module ℂ V]
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (A₁)

def MatrixOn (c : TauCeti.Comodule ℂ (A₁) V) (b : Basis I ℂ V)
    (X : (𝔨) → Matrix I I ℂ) : Prop :=
  ∀ t i, infinitesimal c t (b i) = ∑ j, X t j i • b j

theorem defining_row [FiniteDimensional ℂ (𝔨)]
    (hs : AlgebraicPointsSeparate (A₁)) (hc : ∀ z : A₁, z*z=z → z=0 ∨ z=1)
    (d : TauCeti.Comodule ℂ (A₁) (J → ℂ))
    (X : (𝔨) → Matrix J J ℂ)
    (hd : ∀ t, deriv d t = X t) (u : I → J) (hu : Function.Injective u)
    (hrow : ∀ t i j, X t i (u j) ≠ 0 → i ∈ Set.range u) (b : Basis I ℂ V) :
    ∃ c : TauCeti.Comodule ℂ (A₁) V, MatrixOn c b (fun t ↦ (X t).submatrix u u) := by
  letI := d
  have he : ∀ t, LinearMap.toMatrix (Pi.basisFun ℂ J) (Pi.basisFun ℂ J)
      (lieAction (B := A₁) (J → ℂ) t) = X t := by
    intro t
    rw [LinearMap.toMatrix_eq_toMatrix']
    exact hd t
  obtain ⟨c,hd'⟩ := rational_row_matrices hs hc d (Pi.basisFun ℂ J) X he u hu hrow
  letI := c
  refine ⟨transport c b.equivFun,fun t i ↦ ?_⟩
  apply b.equivFun.injective
  rw [show b.equivFun (infinitesimal (transport c b.equivFun) t (b i)) =
    (X t).submatrix u u *ᵥ b.equivFun (b i) from
      (transport_apply c b.equivFun t (b i)).trans (hd' t _)]
  ext j
  simp [map_sum,Basis.equivFun_apply,Matrix.mulVec_single_one,Finsupp.single_apply,
    Finset.sum_apply,Pi.single_apply,Matrix.mulVec,dotProduct]

#print axioms defining_row
end ClassicalFPP.OrdinaryGrading.RowRotation
