import SharedGK.Modules.Basic
import ClassicalFPP.CartanRootSums

/-! Restricting a positive root sum to an invariant subspace.
For nonpositive real part of c, the operator ad(H) − c is onto
on the positive part of every invariant subspace. -/

noncomputable section
open LieAlgebra Module Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 510000

namespace ClassicalFPP

private theorem difference_surjective_on_others {V : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (c : ℂ) (U : Submodule ℂ V)
    (hU : ∀ x ∈ U, T x ∈ U) (x : V) (hx : x ∈ U)
    (ho : x ∈ ⨆ z : ℂ, ⨆ _ : z ≠ c, T.maxGenEigenspace z) :
    ∃ y ∈ U, T y - c • y = x := by
  let W := ⨆ z : ℂ, ⨆ _ : z ≠ c, T.maxGenEigenspace z
  have hw : W ≤ W.comap T := by
    refine iSup_le fun z ↦ iSup_le fun hz y hy ↦ ?_
    have hev : T.maxGenEigenspace z ≤ W := le_iSup₂_of_le z hz le_rfl
    exact hev (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) z hy)
  let S := U ⊓ W
  let F := T - c • (1 : Module.End ℂ V)
  have hs (y : V) (hy : y ∈ S) : F y ∈ S :=
    S.sub_mem (show T y ∈ S from ⟨hU y hy.1,hw hy.2⟩) (S.smul_mem c hy)
  let G : Module.End ℂ S := F.restrict hs
  have hg : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro y hy
    have he : y.val ∈ T.maxGenEigenspace c := by
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1,by rw [pow_one]; exact congrArg Subtype.val hy⟩
    exact Subtype.ext ((Submodule.disjoint_def.mp (T.independent_maxGenEigenspace c))
      y.val he y.property.2)
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hg (⟨x,hx,ho⟩ : S)
  exact ⟨y.val,y.property.1,congrArg Subtype.val hy⟩

theorem positive_root_preimage {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H : h) (U : Submodule ℂ g) (hU : ∀ y ∈ U, ⁅H.val,y⁆ ∈ U)
    (c : ℂ) (hc : c.re ≤ 0) (x : g) (hx : x ∈ U)
    (hp : x ∈ positiveRootSubalgebra h H) :
    ∃ y ∈ U, ⁅H.val,y⁆ - c • y = x := by
  let T := ad ℂ g H.val
  apply difference_surjective_on_others T c U hU x hx
  suffices he : (positiveRootSubalgebra h H).toSubmodule ≤
      ⨆ z : ℂ, ⨆ _ : z ≠ c, T.maxGenEigenspace z from he hp
  simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
  have hn : χ H ≠ c := fun hz ↦ (ne_of_gt (hc.trans_lt hχ)) (congrArg Complex.re hz)
  refine le_iSup₂_of_le (χ H) hn fun y hy ↦ ?_
  rw [Module.End.mem_maxGenEigenspace]
  exact (LieModule.mem_genWeightSpace g χ y).mp hy H

end ClassicalFPP
