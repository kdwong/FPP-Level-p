import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Differentiation of compact intertwiners on the ABPTV category. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ClassicalFPP.ABPTV
variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}

/-- Equivariance for the compact action implies equivariance for the
embedded compact Lie algebra. This holds for arbitrary pair modules. -/
theorem compact_differential (X Y : GK P) (T : X.V →ₗ[ℂ] Y.V)
    (h : ∀ k x, T (X.compactAction k x) = Y.compactAction k (T x))
    (U : P.group.Lie) (v : X.V) :
    T (X.lieAction (P.embedding U) v) = Y.lieAction (P.embedding U) (T v) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  obtain ⟨a,ha,da⟩ := X.isGK.2.2 U v (f.comp T)
  obtain ⟨b,hb,db⟩ := Y.isGK.2.2 U (T v) f
  have he : a = b := by
    apply P.group.separates
    intro k
    rw [ha,hb,LinearMap.comp_apply,h]
  rw [map_sub,← LinearMap.comp_apply,← da,← db,he,sub_self]

end ClassicalFPP.ABPTV
