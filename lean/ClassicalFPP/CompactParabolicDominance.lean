import ClassicalFPP.LeviCartanTriangular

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

namespace BottomLayerCartan

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

include C

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The original full positive directions lie in nonnegative parabolic
grading. This follows from the parabolic's original adaptedness. -/
theorem fullPositive_le_nonnegativeGrading :
    (positiveRootSubalgebra Q.C.h (C.includeCompact C.positiveElement)).toSubmodule ≤
      Q.gradingPart {z : ℂ | 0 ≤ z.re} := by
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ iSup_le fun ha x hx ↦ ?_
  by_cases hzero : rootSpace Q.C.h (a : Q.C.h → ℂ) = ⊥
  · have hx0 : x = 0 := by
      have hm : x ∈ rootSpace Q.C.h (a : Q.C.h → ℂ) := hx
      rw [hzero] at hm
      exact hm
    exact hx0 ▸ Submodule.zero_mem _
  have hane : a ≠ 0 := by intro he; simpa [he] using ha
  let aw : LieModule.Weight ℂ Q.C.h 𝔤 := ⟨a, hzero⟩
  have hanz : aw.IsNonZero := fun he ↦ hane (DFunLike.coe_injective he)
  let α : Q.C.h.root := ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩
  have hrestrict : (Q.C.rootSystem.root α).comp C.includeCompact ≠ 0 := by
    intro he
    have hz := LinearMap.congr_fun he C.positiveElement
    change a (C.includeCompact C.positiveElement) = 0 at hz
    rw [hz] at ha
    exact (lt_irrefl (0 : ℝ)) ha
  have hp : Q.C.rootBase.IsPos α := (C.positive_full α hrestrict).mpr ha
  have hg : 0 ≤ (a Q.grading).re := Q.adapted α hp
  exact Submodule.mem_iSup_of_mem (a Q.grading) (Submodule.mem_iSup_of_mem hg
    (Module.End.mem_eigenspace_iff.mpr (IsKilling.lie_eq_smul_of_mem_rootSpace hx Q.grading)))

/-- Every original positive compact root direction has nonnegative
parabolic grading, without choosing matrix coordinates. -/
theorem compactPositive_le_nonnegativeGrading :
    (positiveRootSubalgebra D.h D.positiveElement).toSubmodule ≤
      (Q.gradingPart {z : ℂ | 0 ≤ z.re}).comap P.k.incl.toLinearMap := by
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ iSup_le fun ha x hx ↦ ?_
  by_cases hzero : rootSpace D.h (a : D.h → ℂ) = ⊥
  · have hx0 : x = 0 := by
      have hm : x ∈ rootSpace D.h (a : D.h → ℂ) := hx
      rw [hzero] at hm
      exact hm
    exact hx0 ▸ Submodule.zero_mem _
  have hane : a ≠ 0 := by intro he; simpa [he] using ha
  let aw : LieModule.Weight ℂ D.h P.k := ⟨a, hzero⟩
  have hanz : aw.IsNonZero := fun he ↦ hane (DFunLike.coe_injective he)
  let α : D.h.root := ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩
  have hp : 0 < (a C.positiveElement).re := (C.positive_compact α).mpr ha
  have he : (x : 𝔤) ∈
      (LieAlgebra.ad ℂ 𝔤 (C.includeCompact C.positiveElement : 𝔤)).eigenspace
        (a C.positiveElement) := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(C.includeCompact C.positiveElement : 𝔤), (x : 𝔤)⁆ = _
    rw [C.include_eq]
    exact congrArg P.k.incl (C.compactRootSpace_lie_eq_smul a hx C.positiveElement)
  exact C.fullPositive_le_nonnegativeGrading
    (cartan_positive_eigenspace_le Q.C.h (C.includeCompact C.positiveElement) hp he)

/-- The actual parabolic grading is weakly dominant for every prescribed
positive compact root of the original Cartan. -/
theorem compactRoot_grading_nonnegative (α : D.h.root)
    (hα : 0 < (α.1 D.positiveElement).re) : 0 ≤ (α.1 C.compactGrading).re := by
  have hn : (rootSpace D.h (α.1 : D.h → ℂ)).toSubmodule ≠ ⊥ :=
    fun he ↦ α.1.genWeightSpace_ne_bot' (LieSubmodule.toSubmodule_injective he)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hp : x ∈ positiveRootSubalgebra D.h D.positiveElement :=
    LieSubmodule.mem_iSup_of_mem α.1.toLinear (LieSubmodule.mem_iSup_of_mem hα hx)
  have hxpart := C.compactPositive_le_nonnegativeGrading hp
  have he : (x : 𝔤) ∈ Q.gradingAction.eigenspace (α.1 C.compactGrading) := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(Q.grading : 𝔤), (x : 𝔤)⁆ = _
    have hG : (Q.grading : 𝔤) = ((C.compactGrading : P.k) : 𝔤) :=
      (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
    rw [hG]
    exact congrArg P.k.incl (C.compactRootSpace_lie_eq_smul α.1.toLinear hx C.compactGrading)
  by_contra hneg
  have hd : Disjoint (Q.gradingAction.eigenspace (α.1 C.compactGrading))
      (Q.gradingPart {z : ℂ | 0 ≤ z.re}) :=
    Q.gradingAction.eigenspaces_iSupIndep.disjoint_biSup hneg
  exact hx0 (Subtype.ext (Submodule.disjoint_def.mp hd (x : 𝔤) he hxpart))

end BottomLayerCartan
end ClassicalFPP
