import ClassicalFPP.RootGradedLeviRootSpaces
import ClassicalFPP.SectionSixUnitaryNilradical

/-! Root-space support in a faithful matrix representation with diagonal grading. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2800
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace GradedMatrix
open Matrix SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] [Fintype I] [DecidableEq I]
  (f : g →ₗ⁅ℂ⁆ Matrix I I ℂ) (X : H) (a : I → ℝ)
  (he : f X.val = diagonal fun i ↦ (a i : ℂ))

/-- Sum of the root spaces with real grading value in a given set,
with the zero weight included when its grading value belongs to the set. -/
def part (S : Set ℝ) : Submodule ℂ g :=
  ⨆ χ : Module.Dual ℂ H, ⨆ (_ : (χ X).re ∈ S),
    (rootSpace H (χ : H → ℂ)).toSubmodule

theorem part_sup (S : Set ℝ) : part X S ⊔ part X Sᶜ = ⊤ := by
  apply top_unique
  have h := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top' ℂ H g)
  simp only [LieSubmodule.iSup_toSubmodule,LieSubmodule.top_toSubmodule] at h
  rw [← h]
  refine iSup_le fun χ ↦ ?_
  by_cases hs : (χ X).re ∈ S
  · exact le_sup_of_le_left (le_iSup_of_le χ.toLinear (le_iSup_of_le hs le_rfl))
  exact le_sup_of_le_right (le_iSup_of_le χ.toLinear (le_iSup_of_le
    (show (χ X).re ∈ Sᶜ from hs) le_rfl))

include he in
theorem support (S : Set ℝ) {Y : g} (hY : Y ∈ part X S) (i j : I)
    (hij : a i - a j ∉ S) : f Y i j = 0 := by
  unfold part at hY
  induction hY using Submodule.iSup_induction' with
  | zero => simp only [map_zero,Matrix.zero_apply]
  | add z w _ _ hz hw => rw [map_add,Matrix.add_apply,hz,hw,zero_add]
  | mem χ z hz =>
    by_cases hs : (χ X).re ∈ S
    · have hm : z ∈ rootSpace H (χ : H → ℂ) := by
        simpa only [iSup_pos hs,LieSubmodule.mem_toSubmodule] using hz
      have h : ⁅X.val,z⁆ = χ X • z := IsKilling.lie_eq_smul_of_mem_rootSpace hm X
      have h' := congrArg f h
      rw [f.map_lie,he,map_smul] at h'
      have h₀ : matrixGradingAction a (f z) i j = χ X * f z i j :=
        congrArg (fun M ↦ M i j) h'
      rw [matrixGradingAction_entry] at h₀
      by_contra hn
      have hv := congrArg Complex.re (mul_right_cancel₀ hn h₀)
      rw [Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at hv
      exact hij (hv.symm ▸ hs)
    have h : z = 0 := by simpa only [iSup_neg hs,Submodule.mem_bot] using hz
    simp only [h,map_zero,Matrix.zero_apply]

include he in
/-- A faithful matrix realization detects every sum of grading spaces
by the row and column differences of its nonzero entries. -/
theorem mem_iff (hi : Function.Injective f) (S : Set ℝ) (Y : g) :
    Y ∈ part X S ↔ ∀ i j : I, a i - a j ∉ S → f Y i j = 0 := by
  refine ⟨fun h ↦ support f X a he S h,?_⟩
  intro h
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp
    (show Y ∈ part X S ⊔ part X Sᶜ by rw [part_sup]; exact Submodule.mem_top)
  have hz : v = 0 := by
    apply hi
    rw [map_zero]
    apply Matrix.ext
    intro i j
    by_cases hs : a i - a j ∈ S
    · exact support f X a he Sᶜ hv i j (fun hn ↦ hn hs)
    have h' := h i j hs
    rw [← e,map_add,Matrix.add_apply,support f X a he S hu i j hs,zero_add] at h'
    exact h'
  rw [hz,add_zero] at e
  exact e ▸ hu

end GradedMatrix

end ClassicalFPP
