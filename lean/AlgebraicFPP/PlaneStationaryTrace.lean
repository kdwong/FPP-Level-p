import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneGradedInduction
import ClassicalFPP.OrdinaryInductionKernelTrace
import AlgebraicFPP.PlaneBlockDensity
import AlgebraicFPP.PlaneDirectFactor

/-! The relative modular character vanishes on a stationary ideal. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven LieAlgebra Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]




theorem kills_positive {H X : g} (he : ⁅H,X⁆ = 0) (h : ∀ Z : g, ⁅H,⁅X,Z⁆⁆ = 0)
    (Z : g) (hz : Z ∈ positiveAdjointSpace H) : ⁅X,Z⁆ = 0 := by
  suffices positiveAdjointSpace H ≤ LinearMap.ker (ad ℂ g X) from this hz
  refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
  intro z he'
  have ee : ⁅H,z⁆ = a • z := Module.End.mem_eigenspace_iff.mp he'
  have hv := h z
  rw [leibniz_lie,he,zero_lie,zero_add,ee,lie_smul] at hv
  exact (smul_eq_zero.mp hv).resolve_left (fun h₀ ↦ by simpa [h₀] using ha)

namespace Graded
variable {N : NormalizedData P M} {H : g} {i : m →ₗ⁅ℂ⁆ g}
    (T : Graded N H i)

include T in
theorem zero_on_ideal [FiniteDimensional ℂ g] (X : g)
    (he : ⁅H,X⁆ = 0) (h : ∀ Z : g, ⁅H,⁅X,Z⁆⁆ = 0) :
    ∃ t : N.parabolicData.parabolic, t.val = X ∧ N.halfDensity.differential t = 0 ∧
      i (N.parabolicData.projection t) = X := by
  let t : N.parabolicData.parabolic := ⟨X,by rw [T.par]; exact at_zero he⟩
  refine ⟨t,rfl,?_,T.agreement _ _ he (by rw [show t.val = X from rfl,sub_self]; exact Submodule.zero_mem _)⟩
  have h₀ : N.kernelAdjoint t = 0 := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    have hz : N.parabolicData.projection z.val = 0 := z.property
    have hp := T.diff z.val
    rw [hz,map_zero,sub_zero] at hp
    exact kills_positive he h _ hp
  rw [N.halfDensity_eq_kernelTrace,h₀,map_zero,mul_zero]

#print axioms zero_on_ideal
end Graded
end ClassicalFPP.OrdinaryGrading
