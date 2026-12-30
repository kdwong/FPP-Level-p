import ClassicalFPP.ConjugateCartanGrading
import ClassicalFPP.InfinitesimalCharacter

/-! The Borel determined by an ordering compatible with a real grading. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PositiveCartan

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] (C : PositiveCartan g) (H : C.h)

/-- The positive radical lies in the nonnegative part for any real
grading in the closure of the given chamber. -/
theorem positive_le_nonnegativeAdjoint
    (hr : ∀ α : C.h.root, (α.val H).im = 0)
    (hp : ∀ α : C.h.root, 0 < (α.val C.positiveElement).re → 0 ≤ (α.val H).re) :
    positiveRootSubalgebra C.h C.positiveElement ≤ nonnegativeAdjointSubalgebra H.val := by
  change (positiveRootSubalgebra C.h C.positiveElement).toSubmodule ≤
    (nonnegativeAdjointSubalgebra H.val).toSubmodule
  simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ iSup_le fun ha X hX ↦ ?_
  by_cases hzero : rootSpace C.h (a : C.h → ℂ) = ⊥
  · rw [hzero,LieSubmodule.bot_toSubmodule,Submodule.mem_bot] at hX
    exact hX.symm ▸ Submodule.zero_mem _
  have hne : (a : C.h → ℂ) ≠ 0 := by
    intro hz
    rw [show a C.positiveElement = 0 from congrFun hz C.positiveElement,Complex.zero_re] at ha
    exact lt_irrefl _ ha
  let α : C.h.root := ⟨⟨a,hzero⟩,by
    simpa only [LieSubalgebra.root,Finset.mem_filter,Finset.mem_univ,true_and] using
      (show (⟨a,hzero⟩ : LieModule.Weight ℂ C.h g).IsNonZero from hne)⟩
  have he : a H = ((a H).re : ℂ) := Complex.ext rfl (hr α)
  apply Submodule.mem_iSup_of_mem ⟨(a H).re,hp α ha⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H.val,X⁆ = ((a H).re : ℂ) • X
  exact (IsKilling.lie_eq_smul_of_mem_rootSpace hX H).trans (congrArg (· • X) he)

/-- The Cartan lies in degree zero. -/
theorem cartan_le_nonnegativeAdjoint : C.h ≤ nonnegativeAdjointSubalgebra H.val := by
  intro X hX
  apply Submodule.mem_iSup_of_mem ⟨0,le_refl 0⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H.val,X⁆ = (0:ℂ) • X
  rw [zero_smul]
  exact congrArg Subtype.val (LieModule.IsTrivial.trivial H (⟨X,hX⟩ : C.h))

end ClassicalFPP.PositiveCartan
