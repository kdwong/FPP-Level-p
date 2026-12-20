import ClassicalFPP.SectionFourTrivialPrescribedEndTarget
import ClassicalFPP.SectionFourTrivialEndPointCovariance

noncomputable section

open Matrix WithConv Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- The residual quarter turn fixes the active line in the defining
compact representation of the end block. -/
theorem prescribedEndResidualTurn_active_column {n m R j b : ℕ}
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1)) (q : Fin b)
    (y : Fin (n + 1) → ℝ)
    (p : WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) →ₐ[ℂ] ℂ))
    (h : (lemma47SignedWallNativePoint y p).val =
      Matrix.diagonal (fun a ↦ if prescribedEndResidualTurn e a then -Complex.I else 1))
    (a : Fin (m + 1)) :
    endWallActiveMatrix (prescribedEndFrame e q) y p a (Fin.last m) =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) a (Fin.last m) := by
  have hLine : prescribedEndResidualTurn e
      (prescribedEndFrame e q (.inl (Fin.last m))) = false := by
    rw [prescribedEndFrame_line e q]
    simp [prescribedEndResidualTurn, e.injective.eq_iff]
  simp only [endWallActiveMatrix, h, Matrix.submatrix_apply, Function.comp_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases ha : a = Fin.last m
  · subst a
    simp only [if_pos rfl, if_true, hLine, Bool.false_eq_true, if_false]
  · have hFrame : prescribedEndFrame e q (.inl a) ≠
        prescribedEndFrame e q (.inl (Fin.last m)) :=
      fun hEq ↦ ha (Sum.inl.inj ((prescribedEndFrame e q).injective hEq))
    rw [if_neg hFrame, if_neg ha]

end ClassicalFPP.SectionFour
