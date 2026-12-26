import ClassicalFPP.InvolutionProjection
import ClassicalFPP.SpinFullTransition

noncomputable section

open Representation Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X) (i₀ : I)

/-- The fixed Clifford coordinate, normalized to have eigenvalues plus and minus one. -/
def axisInvolution : Module.End ℂ X := -Complex.I • coordinate F i₀

theorem axisInvolution_sq : axisInvolution F i₀ * axisInvolution F i₀ = 1 := by
  simp only [axisInvolution, smul_mul_smul_comm, coordinate_square, neg_mul_neg,
    Complex.I_mul_I, neg_smul, one_smul, neg_neg]

theorem axisInvolution_coordinate_anticommute {j : I} (hij : i₀ ≠ j) :
    axisInvolution F i₀ * coordinate F j = -(coordinate F j * axisInvolution F i₀) := by
  simp only [axisInvolution, smul_mul_assoc, mul_smul_comm, coordinate_anticommute F hij, smul_neg]

variable [LinearOrder I]

theorem axisInvolution_covariant (g : spinGroup (residualForm i₀)) (v : X) :
    axisInvolution F i₀ (fullRepresentation F (residualInclusion i₀ g) v) =
      fullRepresentation F (residualInclusion i₀ g) (axisInvolution F i₀ v) := by
  have h := (residualAxisIntertwiner F i₀).isIntertwining _ _ g v
  change coordinate F i₀ (fullRepresentation F (residualInclusion i₀ g) v) =
    fullRepresentation F (residualInclusion i₀ g) (coordinate F i₀ v) at h
  change (-Complex.I) • coordinate F i₀ (fullRepresentation F (residualInclusion i₀ g) v) =
    fullRepresentation F (residualInclusion i₀ g) ((-Complex.I) • coordinate F i₀ v)
  rw [h, map_smul]

theorem axisInvolution_commute_representation (g : spinGroup (residualForm i₀)) :
    Commute (axisInvolution F i₀) (fullRepresentation F (residualInclusion i₀ g)) :=
  LinearMap.ext fun v ↦ axisInvolution_covariant F i₀ g v

/-- The two axis eigenspaces are actual residual Spin subrepresentations. -/
def axisSubrepresentation (ε : ℂ) :
    Subrepresentation ((fullRepresentation F).comp (residualInclusion i₀)) where
  toSubmodule := (axisInvolution F i₀).eigenspace ε
  apply_mem_toSubmodule g v hv := by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change axisInvolution F i₀ (fullRepresentation F (residualInclusion i₀ g) v) =
      ε • fullRepresentation F (residualInclusion i₀ g) v
    rw [axisInvolution_covariant, hv, map_smul]

variable (ε : ℂ) (hε : ε * ε = 1)

/-- The normalized axis projection, with its actual residual-group equivariance. -/
def axisProjectionIntertwiner : IntertwiningMap
    ((fullRepresentation F).comp (residualInclusion i₀))
    (axisSubrepresentation F i₀ ε).toRepresentation := by
  refine ⟨involutionProjection (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε,
    fun g ↦ LinearMap.ext fun v ↦ ?_⟩
  apply Subtype.ext
  change (involutionProjection (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε
    (fullRepresentation F (residualInclusion i₀ g) v)).val =
      fullRepresentation F (residualInclusion i₀ g)
        (involutionProjection (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε v).val
  simp only [involutionProjection_val, axisInvolution_covariant, map_smul, map_add]

@[simp] theorem axisProjectionIntertwiner_val (v : X) :
    (axisProjectionIntertwiner F i₀ ε hε v).val =
      (1 / 2 : ℂ) • (v + ε • axisInvolution F i₀ v) := rfl

theorem axisProjectionIntertwiner_surjective :
    Function.Surjective (axisProjectionIntertwiner F i₀ ε hε) :=
  involutionProjection_surjective (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε

include hε in
/-- The two residual axis spaces give the full internal direct sum. -/
theorem axisSubrepresentation_isCompl :
    IsCompl (axisSubrepresentation F i₀ ε).toSubmodule
      (axisSubrepresentation F i₀ (-ε)).toSubmodule := by
  let P := axisInvolution F i₀
  let hP := axisInvolution_sq F i₀
  apply IsCompl.of_le
  · intro v hv
    have h₁ := involutionProjection_coe P hP ε hε ⟨v, hv.1⟩
    have h₂ := involutionProjection_opposite P hP ε hε ⟨v, hv.2⟩
    exact congrArg Subtype.val (h₁.symm.trans h₂)
  · intro v _
    exact Submodule.mem_sup.mpr
      ⟨_, (involutionProjection P hP ε hε v).property,
        _, (involutionProjection P hP (-ε) (by simpa using hε) v).property,
        involutionProjection_add_opposite P hP ε hε v⟩

/-- The fibre projection retains the exact scalar of the distinguished Clifford coordinate. -/
theorem axisProjectionIntertwiner_coordinate (v : X) :
    axisProjectionIntertwiner F i₀ ε hε (coordinate F i₀ v) =
      (Complex.I * ε) • axisProjectionIntertwiner F i₀ ε hε v := by
  have h : coordinate F i₀ v = Complex.I • axisInvolution F i₀ v := by
    simp only [axisInvolution, LinearMap.smul_apply, smul_smul, mul_neg,
      Complex.I_mul_I, neg_neg, one_smul]
  change involutionProjection (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε
    (coordinate F i₀ v) = (Complex.I * ε) •
      involutionProjection (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε v
  rw [h, map_smul, involutionProjection_involution, smul_smul]

theorem axisCompression_representation (g : spinGroup (residualForm i₀)) :
    involutionCompression (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε
      (fullRepresentation F (residualInclusion i₀ g)) = (axisSubrepresentation F i₀ ε).toRepresentation g := by
  apply LinearMap.ext
  intro v
  exact involutionProjection_coe (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε
    ((axisSubrepresentation F i₀ ε).toRepresentation g v)

include hε in
/-- In dimension at least two, both residual axis spaces are nonzero. -/
theorem axisSubrepresentation_nontrivial [Nontrivial I] [Nontrivial X] :
    Nontrivial (axisSubrepresentation F i₀ ε).toSubmodule := by
  obtain ⟨j, hj⟩ := exists_ne i₀
  exact nontrivial_eigenspace_of_anticommute (axisInvolution F i₀) (axisInvolution_sq F i₀)
    ε hε (coordinate F j) (coordinate_bijective F j) (axisInvolution_coordinate_anticommute F i₀ hj.symm)

end ClassicalFPP.SpinClifford
