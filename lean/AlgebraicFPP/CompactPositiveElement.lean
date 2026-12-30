import AlgebraicFPP.CompactCartanRoots
import ClassicalFPP.CompactHighestGrading

/-! Positive eigenspaces for any element of the prescribed compact chamber. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactWeightData

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} (D : CompactWeightData P)

/-- An adjoint eigenvector of positive real degree for a dominant
Cartan element belongs to the chosen positive root subalgebra. -/
theorem positive_eigenspace_of_dominant (hD : D.HasKillingNorm)
    (H : D.h) (hH : ∀ α : D.h.root, 0 < (α.val H).re → 0 < (α.val D.positiveElement).re)
    (z : ℂ) (hz : 0 < z.re) :
    (LieAlgebra.ad ℂ P.k (H : P.k)).eigenspace z ≤
      (positiveRootSubalgebra D.h D.positiveElement).toSubmodule := by
  let E := LieAlgebra.ad ℂ P.k (H : P.k)
  let V (t : ℂ) := ⨆ a : {a : Module.Dual ℂ D.h // a H = t},
    (rootSpace D.h (a.val : D.h → ℂ)).toSubmodule
  have hle (t : ℂ) : V t ≤ E.eigenspace t := by
    refine iSup_le fun a x hx ↦ Module.End.mem_eigenspace_iff.mpr ?_
    exact (D.compact_root_action hD a.val hx H).trans
      (congrArg (fun c : ℂ ↦ c • x) a.property)
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    have hs := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' ℂ D.h P.k)
    simp only [LieSubmodule.iSup_toSubmodule,LieSubmodule.top_toSubmodule] at hs
    rw [← hs]
    refine iSup_le fun a ↦ ?_
    exact (le_iSup (fun b : {b : Module.Dual ℂ D.h // b H = a H} ↦
      (rootSpace D.h (b.val : D.h → ℂ)).toSubmodule) ⟨a.toLinear,rfl⟩).trans (le_iSup V _)
  have he : V z = E.eigenspace z :=
    congrFun ((E.eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp hle) z
  change E.eigenspace z ≤ _
  rw [← he]
  simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ ?_
  by_cases hzero : rootSpace D.h (a.val : D.h → ℂ) = ⊥
  · rw [hzero,LieSubmodule.bot_toSubmodule]
    exact bot_le
  have ha : 0 < (a.val H).re := a.property.symm ▸ hz
  have hne : a.val ≠ 0 := by intro h; simpa [h] using ha
  let w : LieModule.Weight ℂ D.h P.k := ⟨a.val,hzero⟩
  have hw : w.IsNonZero := fun h ↦ hne (DFunLike.coe_injective h)
  let α : D.h.root := ⟨w,by simpa [LieSubalgebra.root] using hw⟩
  exact le_iSup_of_le a.val (le_iSup_of_le (hH α ha) le_rfl)

end ClassicalFPP.CompactWeightData
