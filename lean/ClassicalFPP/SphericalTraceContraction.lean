import ClassicalFPP.SphericalActiveMatrixTrace

/-! The contraction of two linear maps by the trace pairing. -/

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

private theorem expand_matrix (X : M₀) :
    X = ∑ p : U × U, X p.1 p.2 • (single p.1 p.2 (1 : ℂ) : M₀) := by
  rw [Fintype.sum_prod_type]
  simp only [smul_single,smul_eq_mul,mul_one]
  exact matrix_eq_sum_single X

private theorem dual_matrix_sum (e : (M₀) ≃ₗ[ℂ] (M₀))
    (he : ∀ X Y, (e X * e Y).trace = (X * Y).trace) (i j : U) :
    (∑ p : U × U, e (single p.1 p.2 1) i j • e (single p.2 p.1 1)) =
      single j i 1 := by
  let Z : M₀ := e.symm (single j i 1)
  have hz : e Z = single j i 1 := e.apply_symm_apply _
  have h (p : U × U) : e (single p.1 p.2 1) i j = Z p.2 p.1 := by
    have t := he (single p.1 p.2 1) Z
    rw [hz, trace_mul_comm, trace_single_mul, trace_single_mul, one_smul, one_smul] at t
    exact t
  simp_rw [h,← map_smul]
  rw [← map_sum]
  refine (congrArg e ?_).trans hz
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simpa only [Fintype.sum_prod_type] using (expand_matrix Z).symm

/-- The sum over two trace-dual bases is invariant under every isometry
of the bilinear trace pairing. -/
theorem trace_contraction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : (M₀) ≃ₗ[ℂ] (M₀)) (he : ∀ X Y, (e X * e Y).trace = (X * Y).trace)
    (B : (M₀) →ₗ[ℂ] (M₀) →ₗ[ℂ] V) :
    (∑ a, ∑ b, B (e (single a b 1)) (e (single b a 1))) =
      ∑ a, ∑ b, B (single a b 1) (single b a 1) := by
  let E : U × U → (M₀) := fun p ↦ single p.1 p.2 1
  let E' : U × U → (M₀) := fun p ↦ single p.2 p.1 1
  have h (p : U × U) : B (e (E p)) (e (E' p)) =
      ∑ q : U × U, B (E q) (e (E p) q.1 q.2 • e (E' p)) := by
    conv_lhs => rw [expand_matrix (e (E p))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,E]
  have ht : (∑ p : U × U, B (e (E p)) (e (E' p))) =
      ∑ p : U × U, B (E p) (E' p) := by
    simp_rw [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← map_sum]
    exact congrArg (B (E q)) (dual_matrix_sum e he q.1 q.2)
  simpa only [Fintype.sum_prod_type,E,E'] using ht

end ClassicalFPP.SectionNine.ActiveBlock
