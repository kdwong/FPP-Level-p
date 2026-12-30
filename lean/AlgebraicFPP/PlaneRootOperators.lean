import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRootSteps
import ClassicalFPP.SectionFourPlaneLevi

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour.RealPlane
variable {n : ℕ} {V l : Type} [AddCommGroup V] [Module ℂ V] [LieRing l] [LieAlgebra ℂ l]
  (ρ : l →ₗ⁅ℂ⁆ End ℂ V) (j : Fin n → planeLie →ₗ⁅ℂ⁆ l)
  (hc : ∀ i k, i ≠ k → ∀ Y, ⁅j i planeH,j k Y⁆ = 0)


/-- The joint circle operators of the real two-dimensional summands. -/
def axes (i : Fin n) : End ℂ V := ρ (j i planeH)

include hc in
/-- A root vector on a single plane changes just that circle weight. -/
theorem step_of_plane (i : Fin n) (Y : planeLie) {r : ℂ}
    (hY : ⁅planeH,Y⁆ = (2*r) • Y) :
    RootStep (axes ρ j) i r (ρ (j i Y)) := by
  intro k v
  have h : ⁅j k planeH,j i Y⁆ = (if k = i then 2*r else (0 : ℂ)) • j i Y := by
    by_cases he : k = i
    · subst k
      rw [if_pos rfl,← LieHom.map_lie,hY,map_smul]
    rw [hc k i he,if_neg he,zero_smul]
  have op := congrArg ρ h
  rw [LieHom.map_lie,map_smul,Ring.lie_def] at op
  have hv := LinearMap.congr_fun op v
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    LinearMap.smul_apply] at hv
  exact (sub_eq_iff_eq_add'.mp hv)

include hc in
theorem step_E (i : Fin n) : RootStep (axes ρ j) i 1 (ρ (j i planeE)) := by
  apply step_of_plane ρ j hc
  rw [mul_one]
  exact plane_sl2.lie_h_e_smul ℂ

include hc in
theorem step_F (i : Fin n) : RootStep (axes ρ j) i (-1) (ρ (j i planeF)) := by
  apply step_of_plane ρ j hc
  rw [mul_neg_one,neg_smul]
  exact plane_sl2.lie_lie_smul_f ℂ

/-- The part centralizing the circle Lie algebra does not change any weight. -/
theorem axes_commute {Z : l} (hZ : ∀ i, ⁅j i planeH,Z⁆ = 0) :
    ∀ i v, axes ρ j i (ρ Z v) = ρ Z (axes ρ j i v) := by
  intro i v
  have op := congrArg ρ (hZ i)
  rw [LieHom.map_lie,map_zero,Ring.lie_def] at op
  exact LinearMap.congr_fun (sub_eq_zero.mp op) v

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
