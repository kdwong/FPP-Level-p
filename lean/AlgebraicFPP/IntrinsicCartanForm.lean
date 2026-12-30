import SharedGK.Modules.Basic
import ClassicalFPP.ClassicalGroup
import Mathlib.Analysis.InnerProductSpace.Trace

/-! Positivity of the intrinsic Cartan form. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor

variable {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L)

/-- On a centerless Lie algebra a positive definite inner product for
which the adjoint of ad x is ad (−θx) implies strict positivity of the
intrinsic twisted Killing form. -/
theorem positive_intrinsic
    (q : InnerProductSpace.Core ℝ L)
    (h : ∀ x y z : L, q.inner ⁅x,y⁆ z = q.inner y ⁅-(θ x),z⁆)
    (hc : ∀ x : L, (∀ y : L, ⁅x,y⁆ = 0) → x = 0) :
    (cartanForm θ).toQuadraticMap.PosDef := by
  letI : InnerProductSpace.Core ℝ L := q
  letI : NormedAddCommGroup L := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ L := InnerProductSpace.ofCore inferInstance
  let b := stdOrthonormalBasis ℝ L
  intro x hx
  let T := ad ℝ L x
  let U := ad ℝ L (-θ x)
  have ht : -killingForm ℝ L x (θ x) = LinearMap.trace ℝ L (T ∘ₗ U) := by
    rw [killingForm_apply_apply,← map_neg]
    simp only [T,U,map_neg,LinearMap.comp_neg]
  have he (i : Fin (Module.finrank ℝ L)) :
      ⟪b i,(T ∘ₗ U) (b i)⟫_ℝ = ⟪U (b i),U (b i)⟫_ℝ := by
    rw [real_inner_comm]
    exact h x (U (b i)) (b i)
  have hi : ∃ i, U (b i) ≠ 0 := by
    by_contra! hz
    have hu : U = 0 := by
      apply b.toBasis.ext
      intro i
      simpa only [b.coe_toBasis,LinearMap.zero_apply] using (hz i)
    have ht' := hc (-θ x) (fun y ↦ DFunLike.congr_fun hu y)
    exact hx (θ.injective ((neg_eq_zero.mp ht').trans θ.map_zero.symm))
  change 0 < -killingForm ℝ L x (θ x)
  rw [ht,LinearMap.trace_eq_sum_inner _ b]
  simp only [he]
  obtain ⟨i,hi⟩ := hi
  apply (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ real_inner_self_nonneg)).mpr
  exact ⟨i,Finset.mem_univ _,real_inner_self_pos.mpr hi⟩

end ClassicalFPP.CompactFactor
