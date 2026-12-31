import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCommonLevi
import Mathlib.LinearAlgebra.DFinsupp

/-! Restriction of an adjoint grading to a commuting centralizer. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open Langlands.RealCoveringGroups OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing


variable {y g : Type} [LieRing y] [LieAlgebra ℂ y] [LieRing g] [LieAlgebra ℂ g]


variable {ι : Type} (s : ι → ℂ) (X : g)

def spectral (s : ι → ℂ) (X : g) := ⨆ i, (ad ℂ g X).eigenspace (s i)

theorem spectral_map (f : g →ₗ⁅ℂ⁆ y) {Z : g} (hz : Z ∈ spectral s X) :
    f Z ∈ spectral s (f X) := by
  unfold spectral at hz ⊢
  induction hz using Submodule.iSup_induction' with
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | mem i x hx =>
    have e : ⁅X,x⁆ = s i • x := Module.End.mem_eigenspace_iff.mp hx
    apply Submodule.mem_iSup_of_mem i
    exact Module.End.mem_eigenspace_iff.mpr (show ⁅f X,f x⁆ = _ by rw [←f.map_lie,e,map_smul])

variable {Y : g}
theorem spectral_centralizer (hs : Function.Injective s)
    (H Z : SRV.elementCentralizer Y) (hz : Z.val ∈ spectral s H.val) :
    Z ∈ spectral s H := by
  obtain ⟨u,hm,he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hz
  change ∑ i ∈ u.support, u i = Z.val at he
  let w := fun i ↦ ⁅Y,u i⁆
  have hw (i : ι) : w i ∈ (ad ℂ g H.val).eigenspace (s i) := by
    have ei : ⁅H.val,u i⁆ = s i • u i := Module.End.mem_eigenspace_iff.mp (hm i)
    have e : ⁅Y,H.val⁆ = 0 := H.property
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H.val,⁅Y,u i⁆⁆ = _
    rw [leibniz_lie,←lie_skew H.val Y,e,neg_zero,zero_lie,zero_add,ei,lie_smul]
  have hw0 : ∑ i ∈ u.support, w i = 0 := by
    unfold w
    rw [←lie_sum,he]
    exact Z.property
  have hi : iSupIndep (fun i ↦ (ad ℂ g H.val).eigenspace (s i)) :=
    (ad ℂ g H.val).eigenspaces_iSupIndep.comp hs
  have hmem (i : ι) : u i ∈ SRV.elementCentralizer Y := by
    by_cases h : i ∈ u.support
    · apply Submodule.disjoint_def.mp (hi i) (w i) (hw i)
      have e : w i = -∑ j ∈ u.support.erase i, w j := by
        rw [eq_neg_iff_add_eq_zero,Finset.add_sum_erase _ _ h,hw0]
      rw [e]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun j hj ↦ Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 (hw j))))
    rw [Finsupp.notMem_support_iff.mp h]
    exact LieSubalgebra.zero_mem _
  let v : ι → SRV.elementCentralizer Y := fun i ↦ ⟨u i,hmem i⟩
  have e : ∑ i ∈ u.support, v i = Z := by
    apply Subtype.ext
    change (SRV.elementCentralizer Y).incl (∑ i ∈ u.support, v i) = _
    rw [map_sum]
    exact he
  rw [← e]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.mpr
    (Subtype.ext (Module.End.mem_eigenspace_iff.mp (hm i))))


theorem restrict_nonnegative (H Z : SRV.elementCentralizer Y)
    (hz : Z.val ∈ nonnegativeAdjointSubalgebra H.val) :
    Z ∈ nonnegativeAdjointSubalgebra H :=
  spectral_centralizer (fun t : {r : ℝ // 0 ≤ r} ↦ (t.val:ℂ))
    (fun _ _ h ↦ Subtype.ext (Complex.ofReal_inj.mp h)) H Z hz

theorem map_nonnegative (f : g →ₗ⁅ℂ⁆ y) {Z : g}
    (hz : Z ∈ nonnegativeAdjointSubalgebra X) :
    f Z ∈ nonnegativeAdjointSubalgebra (f X) :=
  spectral_map (fun t : {r : ℝ // 0 ≤ r} ↦ (t.val:ℂ)) X f hz

theorem spectral_positive : spectral (fun t : {z : ℂ // 0 < z.re} ↦ t.val) X =
    positiveAdjointSpace X := by
  simp only [spectral,positiveAdjointSpace,iSup_subtype]

theorem restrict_positive (H Z : SRV.elementCentralizer Y)
    (hz : Z.val ∈ positiveAdjointSpace H.val) : Z ∈ positiveAdjointSpace H := by
  rw [← spectral_positive] at hz ⊢
  exact spectral_centralizer _ Subtype.val_injective H Z hz

theorem map_positive (f : g →ₗ⁅ℂ⁆ y) {Z : g}
    (hz : Z ∈ positiveAdjointSpace X) : f Z ∈ positiveAdjointSpace (f X) := by
  rw [← spectral_positive] at hz ⊢
  exact spectral_map _ X f hz

#print axioms restrict_positive
#print axioms restrict_nonnegative
end ClassicalFPP.OrdinaryGrading
