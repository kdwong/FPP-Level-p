import SharedGK.Modules.Basic
import ClassicalFPP.RetainedLieResults
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces

/-! Imaginary elements of the compact real Lie algebra. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
namespace ClassicalFPP

/-- The fixed subspace of the complex Cartan involution on which real
conjugation acts by negation is precisely the imaginary multiple of the
fixed subspace over the real numbers. -/
theorem imaginary_compact_of_involutions {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (z : ℂ ⊗[ℝ] L)
    (hθ : complexificationLieEquiv θ z = z) (hconj : complexificationConjugation L z = -z) :
    ∃ X : fixedLieSubalgebra θ, z = Complex.I ⊗ₜ[ℝ] (X : L) := by
  have hr (w : ℂ ⊗[ℝ] L) :
      complexificationPart Complex.reLm (complexificationConjugation L w) =
        complexificationPart Complex.reLm w := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c x => simp [complexificationConjugation_tmul, complexificationPart_tmul]
  have he : complexificationPart Complex.reLm z = -complexificationPart Complex.reLm z := by
    simpa only [hr, map_neg] using congrArg (complexificationPart Complex.reLm) hconj
  have hz : complexificationPart Complex.reLm z = 0 := by
    have hzero : (2 : ℝ) • complexificationPart Complex.reLm z = 0 := by
      rw [two_smul]
      exact (congrArg (complexificationPart Complex.reLm z + ·) he).trans (add_neg_cancel _)
    exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  have hi := complexificationPart_baseChange Complex.imLm θ.toLinearMap z
  change complexificationPart Complex.imLm (complexificationLieEquiv θ z) =
    θ (complexificationPart Complex.imLm z) at hi
  have hx : θ (complexificationPart Complex.imLm z) = complexificationPart Complex.imLm z :=
    hi.symm.trans (congrArg (complexificationPart Complex.imLm) hθ)
  refine ⟨⟨_, (mem_fixedLieSubalgebra θ _).mpr hx⟩, ?_⟩
  simpa only [hz, TensorProduct.tmul_zero, zero_add] using complexification_eq_parts z

end ClassicalFPP
