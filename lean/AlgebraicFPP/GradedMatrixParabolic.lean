import AlgebraicFPP.GradedMatrixSupport
import ClassicalFPP.WeaklyGoodRealization

/-! The three root subspaces in faithful diagonal coordinates. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2800
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ProperThetaStableParabolic
open Matrix SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g I : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) [Fintype I] [DecidableEq I]
  (f : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Matrix I I ℂ) (hi : Function.Injective f) (a : I → ℝ)
  (he : f Q.grading.val = diagonal fun i ↦ (a i : ℂ))

include hi he

theorem parabolic_matrix_iff (Y : ℂ ⊗[ℝ] g) :
    Y ∈ Q.q ↔ ∀ i j, a i < a j → f Y i j = 0 := by
  have h : Q.q.toSubmodule = GradedMatrix.part Q.grading {x | 0 ≤ x} := by
    rw [Q.parabolic_space,← nonnegativeRootSubalgebra_root_space Q.C.h Q.grading]
    simp only [GradedMatrix.part,Set.mem_setOf_eq,nonnegativeRootSubalgebra,
      LieSubmodule.iSup_toSubmodule]
  change Y ∈ Q.q.toSubmodule ↔ _
  rw [h,GradedMatrix.mem_iff f Q.grading a he hi]
  simp only [Set.mem_setOf_eq,not_le,sub_neg]

theorem levi_matrix_iff (Y : ℂ ⊗[ℝ] g) :
    Y ∈ Q.l ↔ ∀ i j, a i ≠ a j → f Y i j = 0 := by
  have h : Q.l.toSubmodule = GradedMatrix.part Q.grading {x | x = 0} := by
    rw [Q.levi_space,← zeroRealRootSubalgebra_root_space Q.C.h Q.grading,
      zeroRealRootSubalgebra_toSubmodule]
    rfl
  change Y ∈ Q.l.toSubmodule ↔ _
  rw [h,GradedMatrix.mem_iff f Q.grading a he hi]
  simp only [Set.mem_setOf_eq,sub_eq_zero,ne_eq]

theorem nilradical_matrix_iff (Y : ℂ ⊗[ℝ] g) :
    Y ∈ Q.u ↔ ∀ i j, ¬ a j < a i → f Y i j = 0 := by
  have h : Q.u.toSubmodule = GradedMatrix.part Q.grading {x | 0 < x} := by
    simp only [u,GradedMatrix.part,Set.mem_setOf_eq,positiveRootSubalgebra,
      LieSubmodule.iSup_toSubmodule]
  change Y ∈ Q.u.toSubmodule ↔ _
  rw [h,GradedMatrix.mem_iff f Q.grading a he hi]
  simp only [Set.mem_setOf_eq,sub_pos]

end ProperThetaStableParabolic

end ClassicalFPP
