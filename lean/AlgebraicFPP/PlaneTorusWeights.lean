import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpectralSupport
import AlgebraicFPP.PlaneWeightSeparation
import ClassicalFPP.PairTensor
import ClassicalFPP.PointRepresentation

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

open WithConv ClassicalFPP.RationalComodule
variable {n : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]

/-- A compact element fixing all circle generators acts by a scalar
on each of the one-dimensional joint weight spaces. -/
theorem axis_scalar (Z : Representations.{0} P)
    (T : Fin n → g) (e : Basis (PlaneSigns n × (Fin n → ℕ)) ℂ Z.V)
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    (he : ∀ u i, Z.action (T i) (e u) = frequency d u i • e u)
    (a : WithConv (A →ₐ[ℂ] ℂ))
    (ha : ∀ i, pointRepresentation P.adjoint a (T i) = T i) (u : PlaneSigns n × (Fin n → ℕ)) :
    ∃ c : ℂ, pointRepresentation Z.coaction a (e u) = c • e u := by
  refine ⟨_,scalar_of_weight e (fun i ↦ Z.action (T i)) (frequency d) he
    (frequency_injective hd) u ?_⟩
  intro i
  have ht := Representations.atPoint_action Z a.ofConv (T i) (e u)
  have hi : atPoint a.ofConv P.adjoint (T i) = T i := ha i
  rw [hi, he, map_smul] at ht
  exact ht.symm

/-- Two compact elements with the same action on the circle generators
have proportional values on each basis vector. -/
theorem axis_proportional (Z : Representations.{0} P)
    (T : Fin n → g) (e : Basis (PlaneSigns n × (Fin n → ℕ)) ℂ Z.V)
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    (he : ∀ u i, Z.action (T i) (e u) = frequency d u i • e u)
    (a b : WithConv (A →ₐ[ℂ] ℂ))
    (ha : ∀ i, atPoint a.ofConv P.adjoint (T i) = atPoint b.ofConv P.adjoint (T i))
    (u : PlaneSigns n × (Fin n → ℕ)) :
    ∃ c : ℂ, atPoint a.ofConv Z.coaction (e u) = c • atPoint b.ofConv Z.coaction (e u) := by
  have h (i) : pointRepresentation P.adjoint (b⁻¹*a) (T i) = T i := by
    have hi : pointRepresentation P.adjoint a (T i) = pointRepresentation P.adjoint b (T i) := ha i
    rw [map_mul,Module.End.mul_apply,hi,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl
  obtain ⟨c,hc⟩ := axis_scalar Z T e hd he _ h u
  refine ⟨c,?_⟩
  have ht := congrArg (pointRepresentation Z.coaction b) hc
  rw [map_smul,← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] at ht
  exact ht

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
