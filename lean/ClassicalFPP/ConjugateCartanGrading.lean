import ClassicalFPP.CartanGradingEigenspaces
import ClassicalFPP.SplitAdjointCompactIntersection

/-! Transport of real gradings to a Cartan subalgebra. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 785000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

theorem map_adjoint_eigenspace (U : g ≃ₗ⁅ℂ⁆ g) (X : g) (z : ℂ) :
    ((ad ℂ g X).eigenspace z).map U.toLinearEquiv.toLinearMap =
      (ad ℂ g (U X)).eigenspace z := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hv' : ⁅X,v⁆ = z • v := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅U X,U v⁆ = z • U v
    rw [← LieEquiv.map_lie,hv',map_smul]
  intro hy
  obtain ⟨v,rfl⟩ := U.surjective y
  refine ⟨v,Module.End.mem_eigenspace_iff.mpr ?_,rfl⟩
  have hy' : ⁅U X,U v⁆ = z • U v := Module.End.mem_eigenspace_iff.mp hy
  apply U.injective
  change U ⁅X,v⁆ = U (z • v)
  rw [LieEquiv.map_lie,map_smul,hy']

/-- The sum of the positive adjoint eigenspaces, using the real part of
the eigenvalue. -/
def positiveAdjointSpace (X : g) : Submodule ℂ g :=
  ⨆ z : ℂ, ⨆ (_ : 0 < z.re), (ad ℂ g X).eigenspace z

theorem map_positiveAdjointSpace (U : g ≃ₗ⁅ℂ⁆ g) (X : g) :
    (positiveAdjointSpace X).map U.toLinearEquiv.toLinearMap =
      positiveAdjointSpace (U X) := by
  simp only [positiveAdjointSpace,Submodule.map_iSup,map_adjoint_eigenspace]

variable [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (Y : h)

theorem positiveAdjointSpace_eq :
    positiveAdjointSpace Y.val = (positiveRootSubalgebra h Y).toSubmodule := by
  apply le_antisymm
  · exact iSup_le fun z ↦ iSup_le fun hz ↦ cartanGrading_positive_eigenspace_le h Y z hz
  simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun α ↦ iSup_le fun hα ↦ ?_
  apply le_iSup_of_le (α Y)
  apply le_iSup_of_le hα
  rw [cartanGrading_eigenspace_eq_rootSum]
  exact le_iSup (fun β : {β : Module.Dual ℂ h // β Y = α Y} ↦
    (rootSpace h (β.1 : h → ℂ)).toSubmodule) ⟨α,rfl⟩

/-- A Cartan element with real root values has a spanning family of
real adjoint eigenspaces, also after conjugation. -/
theorem adjoint_real_span_of_conjugate (U : g ≃ₗ⁅ℂ⁆ g) (X : g) (hU : U X = Y.val)
    (hr : ∀ α : h.root, (α.val Y).im = 0) :
    (⨆ r : ℝ, (ad ℂ g X).eigenspace (r : ℂ)) = ⊤ := by
  have he := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top' ℂ h g)
  simp only [LieSubmodule.iSup_toSubmodule,LieSubmodule.top_toSubmodule] at he
  have ht : (⨆ r : ℝ, (ad ℂ g Y.val).eigenspace (r : ℂ)) = ⊤ := by
    apply top_unique
    rw [← he]
    refine iSup_le fun α ↦ ?_
    have hz : (α Y).im = 0 := by
      by_cases ha : α.IsNonZero
      · exact hr ⟨α,by simpa only [LieSubalgebra.root,Finset.mem_filter,Finset.mem_univ,
          true_and] using ha⟩
      have hw : (α : h → ℂ) = 0 := by
        by_contra hn
        exact ha hn
      rw [show α Y = 0 from congrFun hw Y,Complex.zero_im]
    apply le_iSup_of_le (α Y).re
    rw [show ((α Y).re : ℂ) = α Y by exact Complex.ext rfl hz.symm,
      cartanGrading_eigenspace_eq_rootSum]
    exact le_iSup (fun β : {β : Module.Dual ℂ h // β Y = α Y} ↦
      (rootSpace h (β.1 : h → ℂ)).toSubmodule) ⟨α.toLinear,rfl⟩
  let S := ⨆ r : ℝ, (ad ℂ g X).eigenspace (r : ℂ)
  have hS : S.map U.toLinearEquiv.toLinearMap = ⊤ := by
    simp only [S,Submodule.map_iSup,map_adjoint_eigenspace,hU,ht]
  apply top_unique
  intro x _
  obtain ⟨v,hv,heq⟩ := Submodule.mem_map.mp
    (show U x ∈ S.map U.toLinearEquiv.toLinearMap by rw [hS]; trivial)
  exact (show v = x from U.injective heq) ▸ hv

end ClassicalFPP
