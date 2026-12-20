import ClassicalFPP.SplitSymplecticEndRankOneParabolicAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieAlgebra
import LieGroups.HomomorphismLieAlgebra

/-!
# The rank-one special-linear differential on the original symplectic group

The explicit group isomorphism from `SL₂(ℝ)` to the original rank-one
symplectic group is smooth. Its differential therefore gives a homomorphism
from the trace-zero matrix Lie algebra to the original group Lie algebra.
-/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option autoImplicit false

private instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The inverse of the explicit rank-one symplectic--special-linear
isomorphism is smooth for the transported Lie group structure. -/
theorem rankOneSymplecticSL2_inverse_smooth :
    letI := rankOneSymplecticChartedSpace
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom :
        RealCoveringGroup.RealSL 2 → Matrix.symplecticGroup (Fin 1) ℝ) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  exact TauCeti.Lie.contMDiff_of_continuous_monoidHom
    real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
    real_symplectic_fin_one_SL2_homeomorph.symm.continuous

/-- The differential of the original rank-one root isomorphism, expressed
on the trace-zero matrix Lie algebra. -/
def rankOneSymplecticRootLieHom :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆
      GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ)
        (Matrix.symplecticGroup (Fin 1) ℝ) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  exact (LieGroups.homLieHom
    real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
    rankOneSymplecticSL2_inverse_smooth).comp
      sl2TangentLieEquiv.symm.toLieHom

/-- The proposed rank-one root Lie homomorphism is exactly the derivative
of the original group isomorphism at the identity. -/
theorem rankOneSymplecticRootLieHom_eq_mfderiv
    (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ)
      (RealCoveringGroup.RealSL 2)) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom :
        RealCoveringGroup.RealSL 2 → Matrix.symplecticGroup (Fin 1) ℝ)
      1 X = rankOneSymplecticRootLieHom (sl2TangentLieEquiv X) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  change LieGroups.homLieHom
      real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
      rankOneSymplecticSL2_inverse_smooth X =
    LieGroups.homLieHom
      real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
      rankOneSymplecticSL2_inverse_smooth
        (sl2TangentLieEquiv.symm (sl2TangentLieEquiv X))
  rw [LieEquiv.symm_apply_apply]
