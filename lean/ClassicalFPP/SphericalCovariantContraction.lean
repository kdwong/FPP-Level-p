import ClassicalFPP.SphericalTraceContraction
import ClassicalFPP.CharacterCyclicPairing

noncomputable section
open scoped Classical
open Matrix Finset
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 2700

namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {U : Type*} [Fintype U] [DecidableEq U]
local notation "M₀" => Matrix U U ℂ

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (a : Matrix U U ℂ →ₗ[ℂ] Module.End ℂ V) (F : Matrix U U ℂ →ₗ[ℂ] V)

/-- Acting by the first matrix in each trace-dual pair and multiplying
the argument on the left by the second matrix. -/
def matrixContraction : (M₀) →ₗ[ℂ] V :=
  ∑ i, ∑ j, (a (single i j 1)).comp
    (F.comp (LinearMap.mul ℂ (M₀) (single j i 1)))

theorem contract_apply (X : M₀) :
    matrixContraction a F X = ∑ i, ∑ j, a (single i j 1) (F (single j i 1 * X)) := by
  simp only [matrixContraction,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mul_apply']

theorem contract_mem (S : Submodule ℂ V)
    (ha : ∀ X v, v ∈ S → a X v ∈ S) (hF : ∀ X, F X ∈ S) (X : M₀) :
    matrixContraction a F X ∈ S := by
  rw [contract_apply]
  exact S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ ha _ _ (hF _)

/-- Trace contraction preserves covariance for the same change of basis
on the two copies of the matrix algebra. -/
theorem contract_covariant (e : (M₀) ≃ₗ[ℂ] (M₀)) (u : Module.End ℂ V)
    (hm : ∀ X Y, e (X * Y) = e X * e Y) (ht : ∀ X, (e X).trace = X.trace)
    (ha : ∀ X v, u (a X v) = a (e X) (u v)) (hF : ∀ X, u (F X) = F (e X))
    (X : M₀) :
    u (matrixContraction a F X) = matrixContraction a F (e X) := by
  let B : (M₀) →ₗ[ℂ] (M₀) →ₗ[ℂ] V :=
    LinearMap.mk₂ ℂ (fun Y Z ↦ a Y (F (Z * e X)))
      (by intros; rw [map_add,LinearMap.add_apply])
      (by intros; rw [map_smul,LinearMap.smul_apply])
      (by intros; rw [add_mul,map_add,map_add])
      (by intros; rw [smul_mul_assoc,map_smul,map_smul])
  rw [contract_apply,contract_apply]
  simp_rw [map_sum,ha,hF,hm]
  exact trace_contraction e (fun Y Z ↦ (congrArg Matrix.trace (hm Y Z).symm).trans (ht (Y * Z))) B

/-- The two invariances used above hold for every inner matrix action. -/
theorem inner_covariance (e : (M₀) ≃ₗ[ℂ] (M₀))
    (he : ∃ k : (M₀)ˣ, ∀ X, e X = k.val * X * (↑k⁻¹ : M₀)) :
    (∀ X Y, e (X * Y) = e X * e Y) ∧ ∀ X, (e X).trace = X.trace := by
  obtain ⟨k,hk⟩ := he
  constructor
  · intro X Y
    rw [hk,hk,hk]
    simp only [Matrix.mul_assoc,Units.inv_mul_cancel_left]
  · intro X
    rw [hk]
    exact Matrix.trace_units_conj k X

end ClassicalFPP.SectionNine.ActiveBlock
