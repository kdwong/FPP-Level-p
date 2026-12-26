import ClassicalFPP.SectionSixCliffordRealStructure

/-! Descent from the fixed algebra of the scalar-conjugation involution
to the original real Clifford algebra. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

private def tensorRealPart (V : Type*) [AddCommGroup V] [Module ℝ V] :
    ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp (TensorProduct.map Complex.reLm LinearMap.id)

private theorem tensorRealPart_tmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (z : ℂ) (v : V) : tensorRealPart V (z ⊗ₜ[ℝ] v) = z.re • v := by
  simp [tensorRealPart]

private theorem tensorRealPart_average (B : Type*) [Ring B] [Algebra ℝ B]
    (t : ℂ ⊗[ℝ] B) :
    1 ⊗ₜ[ℝ] tensorRealPart B t = (1 / 2 : ℝ) •
      (t + (Algebra.TensorProduct.congr Complex.conjAe (AlgEquiv.refl (R := ℝ))) t) := by
  induction t with
  | zero => simp
  | tmul z a =>
      rw [tensorRealPart_tmul]
      change (1 : ℂ) ⊗ₜ[ℝ] (z.re • a) =
        (1 / 2 : ℝ) • (z ⊗ₜ[ℝ] a + (starRingEnd ℂ z) ⊗ₜ[ℝ] a)
      rw [← TensorProduct.smul_tmul, ← TensorProduct.add_tmul, TensorProduct.smul_tmul']
      congr 1
      apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  | add u v hu hv =>
      simp only [map_add, TensorProduct.tmul_add]
      rw [hu, hv, ← smul_add]
      congr 1
      abel

private theorem tensorRealPart_fixed (B : Type*) [Ring B] [Algebra ℝ B]
    (t : ℂ ⊗[ℝ] B)
    (ht : (Algebra.TensorProduct.congr Complex.conjAe (AlgEquiv.refl (R := ℝ))) t = t) :
    1 ⊗ₜ[ℝ] tensorRealPart B t = t := by
  rw [tensorRealPart_average, ht, ← two_smul ℝ, smul_smul]
  norm_num

/-- The fixed algebra of the real structure is exactly the image of
the original real coordinate Clifford algebra. -/
theorem coordinateCliffordRealStructure_fixed_iff {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ)
    (x : CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ)))) :
    coordinateCliffordRealStructure w x = x ↔
      ∃ a : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ w),
        complexifyCoordinateClifford w a = x := by
  constructor
  · intro hx
    let E := coordinateCliffordComplexification w
    have ht : (Algebra.TensorProduct.congr Complex.conjAe (AlgEquiv.refl (R := ℝ))) (E x) = E x := by
      have h := congrArg E hx
      change E (E.symm ((Algebra.TensorProduct.congr Complex.conjAe
        (AlgEquiv.refl (R := ℝ))) (E x))) = E x at h
      simpa only [AlgEquiv.apply_symm_apply] using h
    refine ⟨tensorRealPart _ (E x), E.injective ?_⟩
    rw [coordinateCliffordComplexification_real]
    exact tensorRealPart_fixed _ _ ht
  · rintro ⟨a, rfl⟩
    exact coordinateCliffordRealStructure_real w a

end ClassicalFPP.SectionSix
