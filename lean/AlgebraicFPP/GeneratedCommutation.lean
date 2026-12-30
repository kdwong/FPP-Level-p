import AlgebraicFPP.GeneratedRealSubgroup
import AlgebraicFPP.ExponentialCommutation
import SharedGK.RationalRepresentations.Points
import ClassicalFPP.TangentSubgroupProductDominance

/-! Commutation of the algebraic subgroups of two commuting summands. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open scoped RingTheory.LinearMap
attribute [local instance 100] LieRing.ofAssociativeRing
variable (U V : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))

local notation "D₀" => WithConv ((ℂ ⊗[ℝ] A) →ₗ[ℂ] ℂ)
local notation "ι₀" => evaluate.comp (complexPointHom A)

theorem generated_commute (z : D₀)
    (hz : ∀ D ∈ U, Commute (toConv (tangentFunctional (B) D)) z)
    (x : G) (hx : x ∈ generated U) : Commute ((ι₀) x) z := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨D,Z,t,hD,hZ,rfl⟩ := hx
    have he : Exponential D t (complexPoint A (exponentialPoint Z t).ofConv) :=
      hZ.expansion t
    exact he.commutes (hz D hD)
  | one => rw [map_one]; exact Commute.one_left _
  | mul x y _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_left h₂
  | inv x _ h =>
    have he : (ι₀) x⁻¹ * (ι₀) x = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    have hf : (ι₀) x * (ι₀) x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    change (ι₀) x⁻¹ * z = z * (ι₀) x⁻¹
    calc
      _ = (ι₀) x⁻¹ * (z * (ι₀) x) * (ι₀) x⁻¹ := by
        rw [mul_assoc,mul_assoc,hf,mul_one]
      _ = _ := by rw [← h.eq,← mul_assoc,he,one_mul]

theorem subgroup_commute (z : D₀)
    (hz : ∀ D ∈ U, Commute (toConv (tangentFunctional (B) D)) z)
    (p : WithConv ((ℂ ⊗[ℝ] coordinate U) →ₐ[ℂ] ℂ)) :
    Commute (evaluate (pointPullback (F := ℂ) (restrict U) p)) z := by
  apply (conv_commute_iff _ _).mpr
  intro a
  change p.ofConv (restrict U (difference z a)) = 0
  have he : restrict U (difference z a) = 0 :=
    (restriction_eq_zero (generated U) _).mpr (fun x ↦
      (conv_commute_iff _ _).mp (generated_commute U z hz x.val x.property) a)
  rw [he,map_zero]

/-- Two commuting subalgebras generate commuting algebraic subgroups.
It suffices to impose commutation on complex tangent vectors. -/
theorem subgroups_commute (h : ∀ D ∈ U, ∀ E ∈ V, ⁅D,E⁆ = 0)
    (p : WithConv ((ℂ ⊗[ℝ] coordinate U) →ₐ[ℂ] ℂ))
    (q : WithConv ((ℂ ⊗[ℝ] coordinate V) →ₐ[ℂ] ℂ)) :
    Commute (pointPullback (F := ℂ) (restrict U) p)
      (pointPullback (F := ℂ) (restrict V) q) := by
  unfold Commute SemiconjBy
  apply evaluate_injective
  rw [map_mul,map_mul]
  refine (subgroup_commute U _ ?_ p).eq
  intro D hD
  apply Commute.symm
  refine subgroup_commute V _ ?_ q
  intro E hE
  apply Commute.symm
  have he := (tangentFunctionalLieHom (A := (B))).map_lie D E
  rw [h D hD E hE,map_zero,Ring.lie_def] at he
  exact sub_eq_zero.mp he.symm

end ClassicalFPP.CompactFactor
