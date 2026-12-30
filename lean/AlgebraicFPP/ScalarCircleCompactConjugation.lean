import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleMatrixAction

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups

open LieAlgebra SectionNine MatrixRealization Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I K J g l : Type} [Fintype I] [DecidableEq I] [Group K] [Group J]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  {ρ : Representation ℂ K (I → ℂ)} {τ : Representation ℂ J (I → ℂ)}

/-- Conjugation with compact real form in a unitary basis. -/
def CompactConjugation (ρ : Representation ℂ K (I → ℂ)) (σ : K → K) : Prop :=
  ∀ k, arrayOf (ρ (σ k)) = (arrayOf (ρ k⁻¹))ᴴ

variable {σ : J → J} {σ₀ : K → K}
  (hq : K × ℂˣ →* J) (h : ∀ k t, τ (hq (k,t)) = (t : ℂ) • ρ k)
  (hi : Function.Injective τ) (hτ : CompactConjugation τ σ)

include hτ in
theorem unitary_determinant (j : J) (hj : σ j = j) :
    star (LinearMap.det (τ j)) * LinearMap.det (τ j) = 1 := by
  have hc' := hτ j
  rw [hj] at hc'
  have hstar : (arrayOf (τ j))ᴴ = arrayOf (τ j⁻¹) :=
    (congrArg Matrix.conjTranspose hc').trans (Matrix.conjTranspose_conjTranspose _)
  have he := array_inverse τ j⁻¹
  rw [inv_inv,← hstar] at he
  have hz := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one] at hz
  rw [← LinearMap.det_toMatrix']
  exact hz

include h hi hτ in
theorem compact_subgroup_conjugation (hρ : CompactConjugation ρ σ₀) (k : K) :
    σ (hq (k,1)) = hq (σ₀ k,1) := by
  apply hi
  apply (LinearMap.toMatrixAlgEquiv' : Module.End ℂ (I → ℂ) ≃ₐ[ℂ] Matrix I I ℂ).injective
  change arrayOf _ = arrayOf _
  rw [hτ,← map_inv,Prod.inv_mk,inv_one,h,h,Units.val_one,one_smul,one_smul,hρ]

include h hi hτ in
theorem compact_scalar_conjugation (t : ℂˣ) (ht : star (t : ℂ) * (t : ℂ) = 1) :
    σ (hq (1,t)) = hq (1,t) := by
  have he : star ((t⁻¹ : ℂˣ) : ℂ) = (t : ℂ) := by
    have hl : star (t : ℂ) = ((t⁻¹ : ℂˣ) : ℂ) :=
      mul_right_cancel₀ t.ne_zero (ht.trans (Units.inv_mul t).symm)
    rw [← hl,star_star]
  apply hi
  apply (LinearMap.toMatrixAlgEquiv' : Module.End ℂ (I → ℂ) ≃ₐ[ℂ] Matrix I I ℂ).injective
  change arrayOf _ = arrayOf _
  rw [hτ,← map_inv,Prod.inv_mk,inv_one,h,h,map_one]
  unfold arrayOf
  rw [map_smul,map_smul,map_one,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,he]

end ABPTV.ScalarCircle
end ClassicalFPP
