import ClassicalFPP.GroupLikePointCharacter
import ClassicalFPP.RegularHomTranslation
import ClassicalFPP.RationalTangentJordan

/-! The algebraic character of a rational line, including its differential. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A V : Type} [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup V] [Module ℂ V]
  (hA : AlgebraicPointsSeparate A) (c : TauCeti.Comodule ℂ A V) (b : V ≃ₗ[ℂ] ℂ)

include hA in
theorem exists_compact_line_character :
    letI := c
    ∃ η : GroupLike ℂ A,
      (∀ (p : A →ₐ[ℂ] ℂ) v, b (atPoint p c v) = p (η : A) * b v) ∧
      ∀ D : AlgebraicGroupLieAlgebra ℂ A, tangentFunctional A D (η : A) =
        b (RationalComodule.lieAction (B := A) V D (b.symm 1)) := by
  letI := c
  let u := b.symm 1
  let a : A := matrixCoefficient (C := A) b.toLinearMap u
  have he (p : WithConv (A →ₐ[ℂ] ℂ)) :
      p.ofConv a = b ((pointRepresentation c) p u) := matrixCoefficient_atPoint c p _ _
  have h (p : WithConv (A →ₐ[ℂ] ℂ)) (v : V) :
      b ((pointRepresentation c) p v) = p.ofConv a * b v := by
    have hv : v = b v • u := by
      apply b.injective
      rw [map_smul,smul_eq_mul,show b u = 1 from b.apply_symm_apply _,mul_one]
    calc
      _ = b ((pointRepresentation c) p (b v • u)) := congrArg (fun w ↦ b (pointRepresentation c p w)) hv
      _ = _ := by rw [map_smul,map_smul,smul_eq_mul,he,mul_comm]
  have ha : IsGroupLikeElem ℂ a := by
    apply groupLike_of_point_character hA
    · rw [he,map_one,Module.End.one_apply]
      exact b.apply_symm_apply _
    intro k l
    rw [he,map_mul,Module.End.mul_apply,h,← he]
  refine ⟨⟨a,ha⟩,fun p v ↦ h (toConv p) v,?_⟩
  intro D
  exact evaluate_matrixCoefficient_tangent D b.toLinearMap u

end ClassicalFPP.ABPTV
