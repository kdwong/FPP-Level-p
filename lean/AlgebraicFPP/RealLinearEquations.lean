import SharedGK.Modules.Basic
import AlgebraicFPP.RealTracelessCoordinates
import AlgebraicFPP.MatrixInvolutions
import AlgebraicFPP.HermitianConjugationMatrix
import AlgebraicFPP.MatrixAlternatives
import AlgebraicFPP.ClassicalTypeARealForms
import ClassicalFPP.SectionFourUnitaryAmbientUnitarity

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Complexification

variable {g I : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [Fintype I] [DecidableEq I]

open SectionSix SectionNine

theorem complex_linear_of_signature {p q : ℕ} [NeZero (p+q)]
    (f : g →ₗ⁅ℝ⁆ UnitaryMatrixLie p q)
    (h : IsFixedSpecialLinear (hermitianConj (unitarySignatureMatrix p q)) f) :
    ∃ M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin (p+q)),
      ∀ X, M.φ (complexificationConjugation g X) =
        -(unitarySignatureMatrix p q * (M.φ X)ᴴ * unitarySignatureMatrix p q) := by
  have hd := SectionFour.unitarySignatureMatrix_square p q
  obtain ⟨M,hM⟩ := h.realization
    (hermitianConj_involutive _ (signature_selfAdjoint p q) hd)
    (by intro X hx; rw [hermitianConj_trace _ hd,hx,star_zero,neg_zero])
  exact ⟨M,hM⟩

theorem complex_linear_of_real {m : ℕ} {odd : Bool}
    (f : g →ₗ⁅ℝ⁆ Matrix (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1))
      (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)) ℂ)
    (h : IsFixedSpecialLinear (pairedConj TypeBD.opposite (fun _ ↦ 1)) f) :
    ∃ M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)),
      ∀ X i j, M.φ (complexificationConjugation g X) i j =
        star (M.φ X (TypeBD.opposite i) (TypeBD.opposite j)) := by
  obtain ⟨M,hM⟩ := h.realization
    (pairedConj_involutive _ _ TypeBD.opposite_twice (by simp) (by simp))
    (by
      intro X hx
      rw [pairedConj_trace _ _ TypeBD.opposite_twice (by simp),hx,star_zero])
  refine ⟨M,?_⟩
  intro X i j
  rw [hM]
  change (1 : ℂ) * 1 * star (M.φ X (TypeBD.opposite i) (TypeBD.opposite j)) = _
  rw [one_mul,one_mul]

theorem complex_linear_of_quaternionic {n : ℕ} [NeZero n]
    (f : g →ₗ⁅ℝ⁆ Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (h : IsFixedSpecialLinear (pairedConj SectionEight.opposite TypeC.sign) f) :
    ∃ M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin n ⊕ Fin n),
      ∀ X i j, M.φ (complexificationConjugation g X) i j =
        TypeC.sign i * TypeC.sign j *
          star (M.φ X (SectionEight.opposite i) (SectionEight.opposite j)) := by
  let e := TypeC.sign (n := n)
  have he (i) : star (e i) = e i := by cases i <;> simp [e,TypeC.sign]
  have h1 (i) : e i * e i = 1 := by cases i <;> simp [e,TypeC.sign]
  have h2 (i j) : e i * e j * (e (SectionEight.opposite i) * e (SectionEight.opposite j)) = 1 := by
    cases i <;> cases j <;> simp [e,TypeC.sign,SectionEight.opposite]
  obtain ⟨M,hM⟩ := h.realization (pairedConj_involutive _ _ SectionEight.opposite_twice he h2)
    (by
      intro X hx
      rw [pairedConj_trace _ _ SectionEight.opposite_twice h1,hx,star_zero])
  exact ⟨M,fun X i j ↦ congrArg (fun Y ↦ Y i j) (hM X)⟩

end Complexification
end ClassicalFPP.ABPTV
