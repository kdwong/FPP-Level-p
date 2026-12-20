import ClassicalFPP.SectionFiveQuaternionicProduct
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.Opposite
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free

/-! Right complex scalars on the quaternionic fiber. -/

noncomputable section
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

def endQuaternionComplexHom : ℂ →ₐ[ℝ] ℍᵐᵒᵖ :=
  Quaternion.ofComplex.toOpposite
    (fun z w ↦ (Commute.all z w).map Quaternion.ofComplex.toMonoidHom)

instance endQuaternionComplexModule : Module ℂ ℍ :=
  Module.compHom ℍ endQuaternionComplexHom.toRingHom

@[simp] theorem endQuaternionComplex_smul (z : ℂ) (w : ℍ) :
    z • w = w * Quaternion.coeComplex z := rfl

instance endQuaternionComplexTower : IsScalarTower ℝ ℂ ℍ := by
  apply IsScalarTower.of_algebraMap_smul
  intro r w
  change (r : ℂ) • w = r • w
  simp only [endQuaternionComplex_smul, Quaternion.coeComplex_coe, Quaternion.mul_coe_eq_smul]

instance endQuaternionComplexMulComm : SMulCommClass ℂ ℍ ℍ where
  smul_comm z a w := by simp only [smul_eq_mul, endQuaternionComplex_smul, mul_assoc]

theorem endQuaternionComplex_norm (z : ℂ) : ‖Quaternion.coeComplex z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖Quaternion.coeComplex z‖ ^ 2 = Quaternion.normSq (Quaternion.coeComplex z) := by
      rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self]
    _ = Complex.normSq z := by simp [Quaternion.normSq_def', Complex.normSq_apply, pow_two]
    _ = ‖z‖ ^ 2 := (Complex.sq_norm z).symm

instance endQuaternionComplexNormedSpace : NormedSpace ℂ ℍ where
  toModule := endQuaternionComplexModule
  norm_smul_le z w := by
    rw [endQuaternionComplex_smul, norm_mul, endQuaternionComplex_norm]
    exact le_of_eq (mul_comm _ _)

instance endQuaternionComplexInner : InnerProductSpace ℂ ℍ :=
  InnerProductSpace.ofNorm (𝕜 := ℂ) (parallelogram_law_with_norm_mul ℝ)

instance endQuaternionFiniteComplex : Module.Finite ℂ ℍ :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ ℍ

theorem endQuaternionComplex_finrank : Module.finrank ℂ ℍ = 2 := by
  have h := Module.finrank_mul_finrank ℝ ℂ ℍ
  rw [Complex.finrank_real_complex, Quaternion.finrank_eq_four] at h
  omega

end ClassicalFPP.SectionFive
