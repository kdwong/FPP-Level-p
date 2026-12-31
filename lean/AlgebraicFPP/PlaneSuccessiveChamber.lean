import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAdjointCartan
import ClassicalFPP.PositiveGradingBorel
import ClassicalFPP.AdaptedPositiveCartan

/-! A choice of positive roots for two successive real gradings. -/

noncomputable section
open Topology LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false

namespace ClassicalFPP

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

theorem chamber_two_steps (S T : h) :
    ∃ Y : h, (∀ a : h.root, (a.val Y).re ≠ 0) ∧
      ∀ a : h.root, 0 < (a.val Y).re →
        0 ≤ (a.val S).re ∧ ((a.val S).re = 0 → 0 ≤ (a.val T).re) := by
  let v (a : h.root) := (a.val S).re
  let w (a : h.root) := (a.val T).re
  let U : Set ℝ := {u | ∀ a : h.root, v a < 0 → v a + u * w a < 0}
  have ho : IsOpen U := by
    let F := Finset.univ.filter (fun a : h.root ↦ v a < 0)
    have hp := isOpen_biInter_finset (s := F) fun a _ ↦
      isOpen_lt (continuous_const.add (continuous_id.mul continuous_const) :
        Continuous (fun u : ℝ ↦ v a + u * w a)) (continuous_const (y := (0:ℝ)))
    simpa [U,F,Set.ofPred_forall,Set.iInter_subtype] using hp
  have hz : 0 ∈ U := by simp [U]
  have hU : Set.Ioi 0 ∩ U ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin _ (ho.mem_nhds hz)
  obtain ⟨t,ht',ht⟩ := Filter.nonempty_of_mem hU
  obtain ⟨Y,hY,hr⟩ := exists_regular_adapted_element h (S + (t:ℂ) • T)
  refine ⟨Y,hY,fun a ha ↦ ?_⟩
  have he := hr a ha
  rw [map_add,show a.val ((t:ℂ) • T) = (t:ℂ) • a.val T from
    a.val.toLinear.map_smul (t:ℂ) T] at he
  simp only [smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at he
  exact ⟨le_of_not_gt fun hn ↦ (ht a hn).not_ge he,fun h₀ ↦
    nonneg_of_mul_nonneg_right (by rwa [h₀,zero_add] at he) ht'⟩

#print axioms chamber_two_steps
end ClassicalFPP
