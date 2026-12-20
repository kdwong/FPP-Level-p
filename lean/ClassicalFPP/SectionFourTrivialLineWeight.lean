import ClassicalFPP.SectionFourLemma47DiagonalAction
import ClassicalFPP.SectionFourLemma47LineWeight
import ClassicalFPP.SectionFourLemma47Original

/-! Parity of a weight detected by evaluation on a moving trivial line. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

/-- The compact diagonal point that changes the sign of a single
coordinate. -/
def nativeLineSignPoint {n : ℕ} (a : Fin n) :
    (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] ℂ :=
  lemma47NativeDiagonalPoint n (fun i ↦ if i = a then -1 else 1)

/-- If evaluation at the identity intertwines the line sign with its
prescribed action on the inducing representation, an integral weight of
the required parity contributes a nonzero value. -/
theorem exists_detected_weight_of_trivialLine_sign {n : ℕ}
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (η : Fin (n + 1) → ℤ)
    (hη : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (η i : ℂ))))
    {F : Type*} [AddCommGroup F] [Module ℂ F]
    (φ : (Fin δ.dim → ℂ) →ₗ[ℂ] F) (hφ : φ ≠ 0) (a : Fin (n + 1)) (m : ℕ)
    (hsign : ∀ w, φ (atPoint (nativeLineSignPoint a) δ.action w) = (-1 : ℂ) ^ m • φ w) :
    ∃ (w : Fin δ.dim → ℂ) (ξ : ℤ),
      originalCompactMatrixAction (n + 1) δ.action (Matrix.single a a 1) w = (ξ : ℂ) • w ∧
      φ w ≠ 0 ∧ ξ % 2 ≠ ((m + 1 : ℕ) : ℤ) % 2 := by
  classical
  obtain ⟨β, w, hw, hβ⟩ := lemma47_original_map_detects_diagonal_weight δ η hη φ hφ
  have hdiag := (lemma47_original_diagonal_units_iff δ.action β w).mp hβ
  let z : Fin (n + 1) → ℂˣ := fun i ↦ if i = a then -1 else 1
  have ha := lemma47OriginalDiagonalWeight_atPoint (n + 1) δ.action β w hdiag
    (diagonalLaurentEvaluation (n + 1) z)
  rw [diagonalLaurentEvaluation_monomial] at ha
  have hp : (∏ i, (((z i) ^ β i : ℂˣ) : ℂ)) = (((-1 : ℂˣ) ^ β a).val : ℂ) := by
    rw [Finset.prod_eq_single a]
    · simp [z]
    · intro i _ hi
      simp [z, hi]
    · simp
  rw [hp] at ha
  change atPoint (nativeLineSignPoint a) δ.action w = _ at ha
  have he := hsign w
  rw [ha, map_smul] at he
  obtain ⟨r, hr⟩ := lemma47_lineWeight_of_character (β a) m (smul_left_injective ℂ hw he)
  exact ⟨w, β a, hdiag a, hw, by omega⟩

end ClassicalFPP.SectionFour
