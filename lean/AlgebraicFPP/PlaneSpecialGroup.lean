import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiagonalFaithful
import AlgebraicFPP.PlaneSpecialOnto
import AlgebraicFPP.PlaneColumnOrthogonal
import ClassicalFPP.SemisimpleBlockSpecialization

/-! The diagonal rotation group realizes exactly the determinant-one orthogonal matrices. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open WithConv
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PlaneRotation
open SectionSeven.Axes ABPTV.InvariantDifferentials CompactFactor RationalComodule Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
open TauCeti.Comodule TauCeti.GeneralLinear
variable {n : ℕ} {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀))]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) ((Fin n × Bool) → ℂ))
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "ι" => Fin n × Bool
local notation "G" => WithConv ((A) →ₐ[ℂ] ℂ)

structure Special : Prop where
  faithful : letI := c
    Function.Surjective (coordinateBialgHom (H := A) (Module.finBasis ℂ ((ι) → ℂ)))
  injective : Function.Injective (array c)
  image : ∀ X : Matrix (ι) (ι) ℂ, (∃ p, array c p = X) ↔ Xᵀ * X = 1 ∧ det X = 1

theorem special
    (hs : AlgebraicPointsSeparate (A))
    (hc : ∀ a : A, a*a = a → a = 0 ∨ a = 1)
    (ha : IsLinearlyReductive.{0} (A))
    (hi : Function.Injective (deriv c))
    (hp : ∀ Y : Matrix (ι) (ι) ℂ, (∃ X, deriv c X = Y) ↔ Yᵀ = -Y)
    (r : (A) →ₐc[ℂ] DiagonalLaurentCoordinate (Fin n))
    (hr : ∀ i, deriv c (coordinateTangentMap r (diagonalLaurentTangent i)) =
      Complex.I • skewUnit (i,true) (i,false)) : Special c := by
  letI := c
  let b := Module.finBasis ℂ ((ι) → ℂ)
  have hf := coordinates_surjective b hs hc ha (deriv c) hi hp r hr LinearMap.id
    Function.injective_id (fun X v ↦ (deriv_apply c X v).symm)
  refine ⟨hf,?_,?_⟩
  · intro p q he
    have ht : atPoint p.ofConv c = atPoint q.ofConv c := by
      apply LinearMap.ext
      intro v
      rw [←array_apply,←array_apply,he]
    apply WithConv.ofConv_injective
    apply pointMatrix_injective_of_coordinate_surjective b hf
    rw [pointMatrix_toMatrix,pointMatrix_toMatrix,ht]
  have ho := orthogonal c hs hc (fun D ↦ (hp _).mp ⟨D,rfl⟩)
  have hd := PlaneRotation.det_one c hs hc ho
  intro X
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨ho p,hd p⟩
  rintro ⟨hx,hxd⟩
  exact special_onto (LinearEquiv.refl ℂ _) (array c)
    (fun p v ↦ (array_apply c p v).symm) ho hd (deriv c) hi
    (fun D v ↦ (deriv_apply c D v).symm) (fun Y ↦ (hp Y).mpr) X hx hxd

#print axioms special
end ClassicalFPP.OrdinaryGrading.PlaneRotation
