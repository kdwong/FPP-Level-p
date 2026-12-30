import SharedGK.Modules.Basic
import AlgebraicFPP.LinearTraceKernel
import AlgebraicFPP.ScalarCircleDifferentialComparison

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

abbrev columns (f : g →ₗ⁅ℂ⁆ Matrix I I ℂ) : g →ₗ⁅ℂ⁆ Module.End ℂ (I → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix I I ℂ ≃ₐ[ℂ] Module.End ℂ (I → ℂ)).toLieEquiv.toLieHom.comp f

abbrev arrayOf (x : Module.End ℂ (I → ℂ)) : Matrix I I ℂ :=
  LinearMap.toMatrixAlgEquiv' x

theorem arrayOf_columns (f : g →ₗ⁅ℂ⁆ Matrix I I ℂ) (x : g) :
    arrayOf (columns f x) = f x := LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

theorem array_inverse (ρ : Representation ℂ K (I → ℂ)) (k : K) :
    arrayOf (ρ k) * arrayOf (ρ k⁻¹) = 1 := by
  unfold arrayOf
  rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]

theorem array_conjugation {f : g →ₗ⁅ℂ⁆ Matrix I I ℂ}
    (hρ : IsGKModule H ρ (columns f)) (k : K) (x : g) :
    f (H.adjoint k x) = arrayOf (ρ k) * f x * arrayOf (ρ k⁻¹) := by
  have h := congrArg (LinearMap.toMatrixAlgEquiv' :
    Module.End ℂ (I → ℂ) ≃ₐ[ℂ] Matrix I I ℂ) (conjugate_differential hρ k x)
  rw [map_mul,map_mul] at h
  rw [← arrayOf_columns f (H.adjoint k x),← arrayOf_columns f x]
  exact h

theorem traceCharacter_invariant {f : g →ₗ⁅ℂ⁆ Matrix I I ℂ}
    (hρ : IsGKModule H ρ (columns f)) (k : K) (x : g) :
    traceCharacter (f (H.adjoint k x)) = traceCharacter (f x) := by
  rw [array_conjugation hρ]
  have h : arrayOf (ρ k⁻¹) * arrayOf (ρ k) = 1 := by
    simpa only [inv_inv] using array_inverse ρ k⁻¹
  change (_ * _ * _ : Matrix I I ℂ).trace / _ = (f x).trace / _
  rw [Matrix.trace_mul_cycle,h,one_mul]

theorem scalar_conjugation {f : l →ₗ⁅ℂ⁆ Matrix I I ℂ}
    (hτ : IsGKModule Q τ (columns f)) (q : K × ℂˣ →* J)
    (hq : ∀ k t, τ (q (k,t)) = (t : ℂ) • ρ k) (k : K) (t : ℂˣ) (x : l) :
    f (Q.adjoint (q (k,t)) x) = arrayOf (ρ k) * f x * arrayOf (ρ k⁻¹) := by
  rw [array_conjugation hτ,← map_inv]
  change arrayOf (τ (q (k,t))) * f x * arrayOf (τ (q (k⁻¹,t⁻¹))) = _
  rw [hq,hq]
  unfold arrayOf
  rw [map_smul,map_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    Units.mul_inv,one_smul]

end ABPTV.ScalarCircle
end ClassicalFPP
