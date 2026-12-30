import ClassicalFPP.DualTraceFamilies
import ClassicalFPP.SplitAdjointParabolic

/-! Linear characters of a graded parabolic from the centre of its Levi. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g ι J : Type} [LieRing g] [LieAlgebra ℂ g] [Fintype J] [DecidableEq J]
local notation "Mat" => Matrix J J ℂ

variable (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ) {H T : g}

theorem tracePair_zero_of_eigen (h : ⁅H,T⁆ = 0) {X : g} {z : ℂ}
    (he : ⁅H,X⁆ = z • X) (hz : z ≠ 0) : tracePair L T X = 0 := by
  have ht := tracePair_bracket L H X T
  rw [he,h,map_zero,LinearMap.zero_apply,neg_zero,map_smul,LinearMap.smul_apply,
    smul_eq_mul,tracePair_symm L X] at ht
  exact (mul_eq_zero.mp ht).resolve_left hz

/-- Contraction against an element central in the degree-zero algebra
vanishes on the derived algebra of the nonnegative parabolic. -/
theorem tracePair_parabolic_bracket (h : ∀ X : g, ⁅H,X⁆ = 0 → ⁅T,X⁆ = 0)
    {X Y : g} (hX : X ∈ nonnegativeAdjointSubalgebra H)
    (hY : Y ∈ nonnegativeAdjointSubalgebra H) : tracePair L T ⁅X,Y⁆ = 0 := by
  have ht : ⁅H,T⁆ = 0 := by rw [← lie_skew,h H (lie_self _),neg_zero]
  let A := LieAlgebra.ad ℂ g H
  change X ∈ ⨆ r : {r : ℝ // 0 ≤ r}, A.eigenspace (r.val : ℂ) at hX
  change Y ∈ ⨆ r : {r : ℝ // 0 ≤ r}, A.eigenspace (r.val : ℂ) at hY
  induction hX using Submodule.iSup_induction' with
  | zero => rw [zero_lie,map_zero]
  | add X Z _ _ hx hz => rw [add_lie,map_add,hx,hz,zero_add]
  | mem r X hx =>
    have hx' : ⁅H,X⁆ = (r.val:ℂ) • X := Module.End.mem_eigenspace_iff.mp hx
    rcases r.property.eq_or_lt with hr|hr
    · rw [← hr,Complex.ofReal_zero,zero_smul] at hx'
      have he : ⁅X,T⁆ = 0 := by rw [← lie_skew,h X hx',neg_zero]
      rw [tracePair_symm,tracePair_bracket,he,map_zero,LinearMap.zero_apply,neg_zero]
    induction hY using Submodule.iSup_induction' with
    | zero => rw [lie_zero,map_zero]
    | add Y Z _ _ hy hz => rw [LieRing.lie_add,map_add,hy,hz,zero_add]
    | mem s Y hy =>
      have hy' : ⁅H,Y⁆ = (s.val:ℂ) • Y := Module.End.mem_eigenspace_iff.mp hy
      have hn : (r.val:ℂ) + s.val ≠ 0 := by
        rw [← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg hr s.property).ne'
      refine tracePair_zero_of_eigen L ht ?_ hn
      rw [leibniz_lie,hx',hy',smul_lie,lie_smul,add_smul]

/-- The corresponding Lie character. -/
def parabolicTraceCharacter (H T : g) (h : ∀ X : g, ⁅H,X⁆ = 0 → ⁅T,X⁆ = 0) :
    nonnegativeAdjointSubalgebra H →ₗ⁅ℂ⁆ ℂ where
  toLinearMap := (tracePair L T).comp (nonnegativeAdjointSubalgebra H).incl.toLinearMap
  map_lie' {X Y} := by
    change tracePair L T ⁅X.val,Y.val⁆ = ⁅tracePair L T X.val,tracePair L T Y.val⁆
    rw [tracePair_parabolic_bracket L h X.property Y.property,Ring.lie_def,mul_comm,sub_self]

end ClassicalFPP
