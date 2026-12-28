import ClassicalFPP.RationalFirstLevel
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! Adjoint eigenspaces as sums of root spaces. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

section Cartan

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  (h : LieSubalgebra ℂ L) [h.IsCartanSubalgebra] (H : h)

/-- The adjoint eigenspaces of any original full Cartan element are the
sums of its original root spaces with the specified evaluation. -/
theorem cartan_ad_eigenspace_eq_rootSum (z : ℂ) :
    (LieAlgebra.ad ℂ L (H : L)).eigenspace z =
      ⨆ a : {a : Module.Dual ℂ h // a H = z},
        (rootSpace h (a.1 : h → ℂ)).toSubmodule := by
  let E := LieAlgebra.ad ℂ L (H : L)
  let V (t : ℂ) := ⨆ a : {a : Module.Dual ℂ h // a H = t},
    (rootSpace h (a.1 : h → ℂ)).toSubmodule
  have hle (t : ℂ) : V t ≤ E.eigenspace t := by
    refine iSup_le fun a x hx ↦ Module.End.mem_eigenspace_iff.mpr ?_
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hx H).trans
      (congrArg (fun c : ℂ ↦ c • x) a.property)
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    have hs := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top' ℂ h L)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at hs
    rw [← hs]
    refine iSup_le fun a ↦ ?_
    exact (le_iSup (fun b : {b : Module.Dual ℂ h // b H = a H} ↦
      (rootSpace h (b.1 : h → ℂ)).toSubmodule) ⟨a.toLinear, rfl⟩).trans
        (le_iSup V (a H))
  exact (congrFun ((E.eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp hle) z).symm

/-- Every positive adjoint eigenspace belongs to the positive root
subalgebra defined by that same full Cartan element. -/
theorem cartan_positive_eigenspace_le {z : ℂ} (hz : 0 < z.re) :
    (LieAlgebra.ad ℂ L (H : L)).eigenspace z ≤ (positiveRootSubalgebra h H).toSubmodule := by
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  rw [cartan_ad_eigenspace_eq_rootSum h H z]
  refine iSup_le fun a ↦ ?_
  exact le_iSup_of_le a.1 (le_iSup_of_le (a.property.symm ▸ hz) le_rfl)

end Cartan

end ClassicalFPP
