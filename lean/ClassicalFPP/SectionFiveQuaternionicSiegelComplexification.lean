import ClassicalFPP.SectionFiveQuaternionicSiegelLie
import ClassicalFPP.SectionFourSignedSymplecticCayley

/-! The full original Siegel Lie algebra in its unitary complex matrix coordinates. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra ClassicalFPP.SectionFour ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]

omit [Fintype I] in
private theorem unitary_form_star (ε : I → ℝ) :
    star ((Matrix.diagonal ε).map (algebraMap ℝ ℂ)) = (Matrix.diagonal ε).map (algebraMap ℝ ℂ) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.star_apply, Matrix.map_apply, hij, eq_comm]

private theorem unitary_form_square (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    (Matrix.diagonal ε).map (algebraMap ℝ ℂ) * (Matrix.diagonal ε).map (algebraMap ℝ ℂ) = 1 := by
  have he : (Matrix.diagonal ε).map (algebraMap ℝ ℂ) = signedSymplecticSignMatrix ε := by
    ext i j
    by_cases hij : i = j <;> simp [signedSymplecticSignMatrix, Matrix.map_apply, hij]
  rw [he]
  exact signedSymplecticSignMatrix_square ε hε

variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "l₀" => quaternionicSiegelRealLie ε hε
local notation "e" => quaternionicSiegelRealLieEquiv ε hε
local notation "E" => quaternionicSymplecticComplexification ε hε

def quaternionicSiegelComplexification :
    (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ Matrix I I ℂ :=
  (complexificationLieEquiv (e).symm).trans
    (unitaryComplexificationEquiv (Matrix.diagonal ε) (unitary_form_star ε) (unitary_form_square ε hε))

theorem quaternionicSiegelComplexification_tmul (c : ℂ) (A : unitarySignatureLie (Matrix.diagonal ε)) :
    quaternionicSiegelComplexification ε hε (c ⊗ₜ[ℝ] (e) A) = c • A.val := by
  change unitaryComplexificationEquiv (Matrix.diagonal ε) (unitary_form_star ε) (unitary_form_square ε hε)
    (complexificationLieEquiv (e).symm (c ⊗ₜ[ℝ] (e) A)) = _
  rw [complexificationLieEquiv_tmul, (e).symm_apply_apply, unitaryComplexificationEquiv_tmul]

theorem quaternionicSiegelComplexification_matrix (z : ℂ ⊗[ℝ] l₀) :
    (E) (complexificationLieHom (l₀).incl z) =
      symplecticLevi (quaternionicSiegelComplexification ε hε z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c Y =>
    obtain ⟨A, rfl⟩ := (e).surjective Y
    change (E) ((l₀).incl.toLinearMap.baseChange ℂ (c ⊗ₜ[ℝ] (e) A)) = _
    rw [LinearMap.baseChange_tmul]
    change (E) (c ⊗ₜ[ℝ] ((e) A).val) =
      symplecticLevi (quaternionicSiegelComplexification ε hε (c ⊗ₜ[ℝ] (e) A))
    rw [quaternionicSiegelComplexification_tmul ε hε c A]
    exact (show (E) (c ⊗ₜ[ℝ] ((e) A).val) = c • symplecticLevi A.val from
      quaternionicSymplecticComplexificationMap_tmul ε c ((e) A).val).trans
        (map_smul symplecticLevi c A.val).symm

theorem quaternionicSiegelComplexification_conjugation (z : ℂ ⊗[ℝ] l₀) :
    quaternionicSiegelComplexification ε hε (complexificationConjugation l₀ z) =
      unitarySignatureConjugation (Matrix.diagonal ε) (quaternionicSiegelComplexification ε hε z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c Y =>
    obtain ⟨A, rfl⟩ := (e).surjective Y
    rw [complexificationConjugation_tmul]
    change quaternionicSiegelComplexification ε hε ((starRingEnd ℂ) c ⊗ₜ[ℝ] (e) A) =
      unitarySignatureConjugation (Matrix.diagonal ε)
        (quaternionicSiegelComplexification ε hε (c ⊗ₜ[ℝ] (e) A))
    rw [quaternionicSiegelComplexification_tmul ε hε _ A,
      quaternionicSiegelComplexification_tmul ε hε c A, (unitarySignatureConjugation _).map_smulₛₗ,
      (unitarySignatureConjugation_fixed_iff _ (unitary_form_square ε hε) A.val).mpr A.property]

end ClassicalFPP.SectionFive
