import ClassicalFPP.SectionFiveQuaternionicLineGeneralLinear
import ClassicalFPP.SectionFiveQuaternionicLineDegreeCompensation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnitsAlgebraDifferential
import Mathlib.Analysis.Matrix.Normed

/-! The actual differential of the original quaternionic defining homomorphism. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Quaternion Manifold ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
local notation "J₂" => Fin 1 ⊕ Fin 1
local notation "M" => Matrix J₂ J₂ ℂ

private local instance : CompleteSpace M := FiniteDimensional.complete ℂ M
private local instance : ChartedSpace M (Matrix.GeneralLinearGroup J₂ ℂ) := Units.instChartedSpace

/-- The prescribed quaternionic defining matrices form a real algebra
homomorphism, extending the already established ring homomorphism. -/
def quaternionicLineLeftMatrixAlgHom : ℍ →ₐ[ℝ] M where
  __ := quaternionicLineLeftMatrixHom
  commutes' r := by
    have hr : quaternionComplexCoordinates (r : ℍ) = ((r : ℂ), 0) := by
      change ((⟨r, 0⟩ : ℂ), (⟨0, -0⟩ : ℂ)) = ((r : ℂ), 0)
      apply Prod.ext <;> apply Complex.ext <;> norm_num
    change quaternionicLineLeftMatrix (r : ℍ) = algebraMap ℝ M r
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [quaternionicLineLeftMatrix, hr, Matrix.fromBlocks,
        Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

/-- The native defining representation acts by exactly the matrix
whose group differential is computed below, on every quaternionic
unit and every vector in the prescribed two complex coordinates. -/
theorem quaternionicLineComplexLeft_matrix (q : ℍˣ) (z : ℂ × ℂ) :
    let v : J₂ → ℂ := Sum.elim (fun _ ↦ z.1) (fun _ ↦ z.2)
    quaternionicLineComplexLeft q z =
      ((quaternionicLineLeftMatrix (q : ℍ)).mulVec v (.inl 0),
       (quaternionicLineLeftMatrix (q : ℍ)).mulVec v (.inr 0)) := by
  intro v
  change quaternionComplexCoordinates ((q : ℍ) * quaternionComplexCoordinates.symm z) = _
  rw [quaternionComplexCoordinates_mul, quaternionComplexCoordinates.apply_symm_apply]
  simp [quaternionicLineLeftMatrix, v, Matrix.fromBlocks, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- The original quaternionic defining group homomorphism is smooth.
In the actual tangent coordinates obtained by differentiating the
inclusions of the unit groups into their algebras, its differential is
exactly the prescribed quaternionic matrix, on every tangent vector. -/
theorem quaternionicLineGeneralLinear_smooth_differential :
    ContMDiff 𝓘(ℝ, ℍ) 𝓘(ℝ, M) ∞ quaternionicLineGeneralLinear ∧
      ∀ Y : GroupLieAlgebra 𝓘(ℝ, ℍ) ℍˣ,
        LieGroups.unitsLieAlgebraEquiv
          (LieGroups.homLieDifferential (I := 𝓘(ℝ, ℍ)) (J := 𝓘(ℝ, M))
            quaternionicLineGeneralLinear Y) =
          quaternionicLineLeftMatrix (LieGroups.unitsLieAlgebraEquiv Y) := by
  exact contMDiff_units_map_and_differential quaternionicLineLeftMatrixAlgHom

end ClassicalFPP.SectionFive
