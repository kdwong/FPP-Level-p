import ClassicalFPP.SectionFourSymplecticGroupCharacter
import ClassicalFPP.SectionSixUnitaryGroups

/-! Unitary Levi matrices in the signature realization of Sp(p,q). -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix ClassicalFPP.SectionFour ClassicalFPP.SectionSix

namespace ClassicalFPP.SectionFive

variable {I : Type*} [Fintype I] [LinearOrder I]
local notation "M" => Matrix I I ℂ

/-- The symplectic matrices preserving diag(D,D), with D=diag(epsilon).
For p positive and q negative signs this is the signature matrix realization. -/
def quaternionicSymplecticMatrixGroup (ε : I → ℝ) : Subgroup (Matrix.symplecticGroup I ℂ) :=
  (unitarySignatureGroup (doubledRealForm (Matrix.diagonal ε))).comap
    (Matrix.symplecticGroup I ℂ).subtype.toHomUnits

theorem quaternionicSymplecticMatrixGroup_mem (ε : I → ℝ) (g : Matrix.symplecticGroup I ℂ) :
    g ∈ quaternionicSymplecticMatrixGroup ε ↔ g.val.conjTranspose *
      (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ) * g.val =
        (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ) := Iff.rfl

private theorem inverse_transpose_preserves_signature (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (g : unitarySignatureGroup (Matrix.diagonal ε)) :
    (g.val⁻¹).val.transpose.conjTranspose * (Matrix.diagonal ε).map (algebraMap ℝ ℂ) *
      (g.val⁻¹).val.transpose = (Matrix.diagonal ε).map (algebraMap ℝ ℂ) := by
  let D : M := (Matrix.diagonal ε).map (algebraMap ℝ ℂ)
  let A : M := g.val
  have hD : D * D = 1 := by
    have hr : Matrix.diagonal ε * Matrix.diagonal ε = (1 : Matrix I I ℝ) := by
      rw [Matrix.diagonal_mul_diagonal]
      simpa only [hε] using (Matrix.diagonal_one (n := I) (α := ℝ))
    change (Matrix.diagonal ε).map (algebraMap ℝ ℂ) *
      (Matrix.diagonal ε).map (algebraMap ℝ ℂ) = 1
    rw [← Matrix.map_mul, hr, Matrix.map_one] <;> simp
  have hDt : D.transpose = D := by
    ext i j
    by_cases hij : i = j <;> simp [D, Matrix.diagonal_apply, hij, eq_comm]
  have hu : A.conjTranspose * D * A = D := g.property
  have hDi : D⁻¹ = D := Matrix.inv_eq_left_inv hD
  have hAi : (g.val⁻¹).val = A⁻¹ := Matrix.coe_units_inv g.val
  have h := congrArg (fun X : M ↦ X⁻¹.transpose) hu
  change (g.val⁻¹).val.transpose.conjTranspose * D * (g.val⁻¹).val.transpose = D
  rw [hAi]
  simpa only [Matrix.mul_inv_rev, Matrix.transpose_mul, hDi, hDt,
    ← Matrix.conjTranspose_nonsing_inv,
    ← Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.mul_assoc] using h

private theorem signature_form_blocks (ε : I → ℝ) :
    (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks ((Matrix.diagonal ε).map (algebraMap ℝ ℂ)) 0 0
        ((Matrix.diagonal ε).map (algebraMap ℝ ℂ)) := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [doubledRealForm, Matrix.fromBlocks, Matrix.diagonal_apply, hij]

/-- The full Hermitian-form equation is equivalent to the unitary
condition on the defining Levi block. -/
theorem quaternionic_symplecticLevi_mem_iff (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (g : Matrix.GeneralLinearGroup I ℂ) :
    symplecticLeviGroup g ∈ quaternionicSymplecticMatrixGroup ε ↔
      g ∈ unitarySignatureGroup (Matrix.diagonal ε) := by
  constructor
  · intro hg
    have hf := (quaternionicSymplecticMatrixGroup_mem ε _).mp hg
    change (Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose).conjTranspose *
      (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ) *
        Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose = _ at hf
    rw [signature_form_blocks] at hf
    have h := congrArg Matrix.toBlocks₁₁ hf
    change g.val.conjTranspose * (Matrix.diagonal ε).map (algebraMap ℝ ℂ) * g.val =
      (Matrix.diagonal ε).map (algebraMap ℝ ℂ)
    simpa only [Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.toBlocks_fromBlocks₁₁] using h
  · intro hg
    have hu : g.val.conjTranspose * (Matrix.diagonal ε).map (algebraMap ℝ ℂ) * g.val =
        (Matrix.diagonal ε).map (algebraMap ℝ ℂ) := hg
    have hl := inverse_transpose_preserves_signature ε hε
      (⟨g, hg⟩ : unitarySignatureGroup (Matrix.diagonal ε))
    apply (quaternionicSymplecticMatrixGroup_mem ε _).mpr
    change (Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose).conjTranspose *
      (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ) *
        Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose = _
    rw [signature_form_blocks]
    simp only [Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    rw [hu, hl]

def quaternionicUnitaryLeviHom (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    unitarySignatureGroup (Matrix.diagonal ε) →* quaternionicSymplecticMatrixGroup ε where
  toFun g := ⟨symplecticLeviGroup g.val, (quaternionic_symplecticLevi_mem_iff ε hε g.val).mpr g.property⟩
  map_one' := Subtype.ext (map_one symplecticLeviGroup)
  map_mul' g h := Subtype.ext (map_mul symplecticLeviGroup g.val h.val)

theorem quaternionicUnitaryLeviHom_injective (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    Function.Injective (quaternionicUnitaryLeviHom ε hε) := by
  intro g h he
  apply Subtype.ext
  apply Units.ext
  simpa [quaternionicUnitaryLeviHom, symplecticLeviGroup, symplecticLeviGroupMatrix] using
    congrArg (fun a : quaternionicSymplecticMatrixGroup ε ↦ a.val.val.toBlocks₁₁) he

end ClassicalFPP.SectionFive
