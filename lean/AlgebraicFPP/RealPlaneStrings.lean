import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourPlaneDiscreteSeriesWeights

noncomputable section
open scoped Classical TensorProduct
open ClassicalFPP.SectionFour.RealPlane
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns

/-- The two strings of weights of a discrete plane are separately
invariant under the Lie algebra. This includes the two limits of
discrete series of lowest absolute weight one. -/
theorem lie_on_string {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : planeDiscreteCarrier →ₗ[ℂ] V) (U : Submodule ℂ V)
    (s : Bool) (h : ∀ j, f (planeDiscreteBasis s j) ∈ U)
    (k : ℕ) (X : planeLie) (n : ℕ) :
    f (planeDiscreteLieAction k X (planeDiscreteBasis s n)) ∈ U := by
  have he : f (planeDiscreteE k (planeDiscreteBasis s n)) ∈ U := by
    cases s with
    | true => rw [planeDiscreteE_positive]; exact h _
    | false =>
      cases n with
      | zero => rw [planeDiscreteE_negative_zero,map_zero]; exact U.zero_mem
      | succ n => rw [planeDiscreteE_negative_succ,map_smul]; exact U.smul_mem _ (h n)
  have hf : f (planeDiscreteF k (planeDiscreteBasis s n)) ∈ U := by
    cases s with
    | false => rw [planeDiscreteF_negative]; exact h _
    | true =>
      cases n with
      | zero => rw [planeDiscreteF_positive_zero,map_zero]; exact U.zero_mem
      | succ n => rw [planeDiscreteF_positive_succ,map_smul]; exact U.smul_mem _ (h n)
  have hh : f (planeDiscreteH k (planeDiscreteBasis s n)) ∈ U := by
    rw [planeDiscreteH_basis,map_smul]
    exact U.smul_mem _ (h n)
  have hm : X ∈ plane_sl2.toLieSubalgebra ℂ := by rw [plane_sl2_spans]; trivial
  obtain ⟨x,y,z,hx⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hm
  rw [plane_sl2.lie_e_f] at hx
  subst X
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    planeDiscreteLieAction_E, planeDiscreteLieAction_F, planeDiscreteLieAction_H]
  repeat' first | apply U.add_mem | apply U.smul_mem | assumption

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
