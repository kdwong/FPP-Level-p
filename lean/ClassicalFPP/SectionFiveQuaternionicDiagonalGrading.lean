import ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility
import ClassicalFPP.SectionFiveMinusculeWeights
import ClassicalFPP.SectionFiveSiegelContainment
import ClassicalFPP.SectionFourOriginalFullCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition

/-! Positive diagonal gradings on the original quaternionic real form. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra LieModule ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "spC" => LieAlgebra.Symplectic.sp I ℂ
local notation "h" => minusculeCartan (I := I)

def symplecticDiagonalParameter (a : I → ℝ) : h :=
  ⟨symplecticLevi (Matrix.diagonal (fun i ↦ (a i : ℂ))), minusculeCartan_diagonal _⟩

theorem symplecticDiagonalParameter_eigenvalue_real (a : I → ℝ) (t : ℂ) (X : spC)
    (hX : X ≠ 0) (he : ⁅(symplecticDiagonalParameter a).val, X⁆ = t • X) : t.im = 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, X.val i j ≠ 0 := by
    by_contra! hz
    apply hX
    apply Subtype.ext
    ext i j
    exact hz i j
  have he' := congrArg (fun Y : spC ↦ Y.val i j) he
  change ((symplecticLevi (Matrix.diagonal (fun i ↦ (a i : ℂ)))).val * X.val -
    X.val * (symplecticLevi (Matrix.diagonal (fun i ↦ (a i : ℂ)))).val) i j = t * X.val i j at he'
  rw [symplecticLevi_diagonal_matrix, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at he'
  have ht : t = nativeSignedDiagonal (fun i ↦ (a i : ℂ)) i -
      nativeSignedDiagonal (fun i ↦ (a i : ℂ)) j := by
    apply mul_right_cancel₀ hij
    exact he'.symm.trans (by ring)
  rw [ht]
  cases i <;> cases j <;> simp [nativeSignedDiagonal]

theorem positive_diagonal_root_parabolic_le_siegel (a : I → ℝ) (ha : ∀ i, 0 < a i) :
    nonnegativeRootSubalgebra h (symplecticDiagonalParameter a) ≤ symplecticSiegelParabolic I := by
  intro X hX
  change X ∈ ⨆ χ : Module.Dual ℂ h,
    ⨆ (_ : 0 ≤ (χ (symplecticDiagonalParameter a)).re), rootSpace h (χ : h → ℂ) at hX
  induction hX using LieSubmodule.iSup_induction' with
  | zero => exact (symplecticSiegelParabolic I).zero_mem
  | add X Y _ _ hX hY => exact (symplecticSiegelParabolic I).add_mem hX hY
  | mem χ X hX =>
    by_cases hχ : 0 ≤ (χ (symplecticDiagonalParameter a)).re
    · have hx : X ∈ rootSpace h (χ : h → ℂ) := by simpa [hχ] using hX
      by_cases hz : X = 0
      · exact hz.symm ▸ (symplecticSiegelParabolic I).zero_mem
      have he := IsKilling.lie_eq_smul_of_mem_rootSpace hx (symplecticDiagonalParameter a)
      have him := symplecticDiagonalParameter_eigenvalue_real a _ X hz he
      have hr : χ (symplecticDiagonalParameter a) = ((χ (symplecticDiagonalParameter a)).re : ℂ) :=
        Complex.ext rfl him
      exact positive_diagonal_nonnegative_eigen_mem_siegel a ha _ hχ X (hr ▸ he)
    · have hz : X = 0 := by simpa [hχ] using hX
      exact hz.symm ▸ (symplecticSiegelParabolic I).zero_mem

variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε

def quaternionicDiagonalGrading (a : I → ℝ) : ℂ ⊗[ℝ] g₀ :=
  (E).symm (symplecticDiagonalParameter a).val

theorem quaternionicDiagonalGrading_matrix (a : I → ℝ) :
    (E) (quaternionicDiagonalGrading ε hε a) = (symplecticDiagonalParameter a).val :=
  (E).apply_symm_apply _

theorem quaternionicDiagonalGrading_theta (a : I → ℝ) :
    complexificationLieEquiv (quaternionicSymplecticCartan ε hε)
      (quaternionicDiagonalGrading ε hε a) = quaternionicDiagonalGrading ε hε a := by
  apply (E).injective
  apply Subtype.ext
  change ((E) (complexificationLieEquiv (quaternionicSymplecticCartan ε hε)
    (quaternionicDiagonalGrading ε hε a))).val = ((E) (quaternionicDiagonalGrading ε hε a)).val
  rw [quaternionicSymplecticComplexification_theta ε hε _, quaternionicDiagonalGrading_matrix ε hε a]
  change _ * (symplecticLevi (Matrix.diagonal (fun i ↦ (a i : ℂ)))).val * _ =
    (symplecticLevi (Matrix.diagonal (fun i ↦ (a i : ℂ)))).val
  rw [quaternionicSignatureForm_complex, symplecticLevi_diagonal_matrix,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have hc (i : I) : (ε i : ℂ) * (ε i : ℂ) = 1 := by exact_mod_cast hε i
  cases i with
  | inl i => change (ε i : ℂ) * (a i : ℂ) * (ε i : ℂ) = (a i : ℂ)
             linear_combination (a i : ℂ) * hc i
  | inr i => change (ε i : ℂ) * -(a i : ℂ) * (ε i : ℂ) = -(a i : ℂ)
             linear_combination -(a i : ℂ) * hc i

def quaternionicGradedParabolic (a : I → ℝ) : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) :=
  (nonnegativeRootSubalgebra h (symplecticDiagonalParameter a)).comap (E).toLieHom

theorem quaternionicGradedParabolic_le_siegel (a : I → ℝ) (ha : ∀ i, 0 < a i) :
    quaternionicGradedParabolic ε hε a ≤ (symplecticSiegelParabolic I).comap (E).toLieHom :=
  fun _ hX ↦ positive_diagonal_root_parabolic_le_siegel a ha hX

end ClassicalFPP.SectionFive
