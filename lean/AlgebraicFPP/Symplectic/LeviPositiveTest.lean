import ClassicalFPP.CartanGradingEigenspaces

/-! Restriction of the positive root spaces to a subalgebra containing the Cartan. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {g l V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] [LieRing l] [LieAlgebra ℂ l] [AddCommGroup V] [Module ℂ V]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)

private theorem positive_weight_re {χ : Module.Dual ℂ (h)} {x : g}
    (hx : x ≠ 0) (hxr : x ∈ rootSpace (h) χ) (hxp : x ∈ positiveRootSubalgebra h H) :
    0 < (χ H).re := by
  by_contra hn
  let F : Module.Dual ℂ (h) → LieSubmodule ℂ (h) g := fun α ↦ rootSpace (h) α
  let S : Set (Module.Dual ℂ (h)) := {α | 0 < (α H).re}
  have hi : iSupIndep F :=
    (iSupIndep_genWeightSpace (M := g) (L := h) (R := ℂ)).comp
      (fun α β he ↦ DFunLike.coe_injective he)
  have hd : Disjoint (F χ).toSubmodule (⨆ α ∈ S, F α).toSubmodule :=
    LieSubmodule.disjoint_toSubmodule.mpr
      (hi.disjoint_biSup (x := χ) (y := S) (show χ ∉ S from hn))
  exact hx (Submodule.disjoint_def.mp hd x hxr hxp)

/-- On a subalgebra containing the Cartan subalgebra, a linear map vanishes
on the positive part as soon as it vanishes on each positive root vector. -/
theorem vanishes_on_positive_of_root_vectors
    (i : l →ₗ⁅ℂ⁆ g) (hi : Function.Injective i)
    (j : h →ₗ[ℂ] l) (hj : ∀ T, i (j T) = T.val)
    (f : l →ₗ[ℂ] V)
    (test : ∀ (Y : l) (χ : Module.Dual ℂ h), i Y ∈ positiveRootSubalgebra h H →
      0 < (χ H).re → (∀ T, ⁅j T,Y⁆ = χ T • Y) → f Y = 0) :
    ∀ Y, i Y ∈ positiveRootSubalgebra h H → f Y = 0 := by
  letI : FiniteDimensional ℂ l := FiniteDimensional.of_injective i.toLinearMap hi
  let k : h →ₗ⁅ℂ⁆ l :=
    { j with
      map_lie' := by
        intro T U
        apply hi
        change i (j ⁅T,U⁆) = i ⁅j T,j U⁆
        rw [i.map_lie, hj, hj, hj]
        rfl }
  letI : LieRingModule h l := LieRingModule.compLieHom l k
  letI : LieModule ℂ h l := LieModule.compLieHom l k
  let I : l →ₗ⁅ℂ,h⁆ g :=
    { toLinearMap := i.toLinearMap
      map_lie' := by
        intro T Y
        change i ⁅j T,Y⁆ = ⁅T.val,i Y⁆
        rw [i.map_lie, hj] }
  let S : LieSubmodule ℂ h l :=
    (⨆ χ : Module.Dual ℂ h, ⨆ (_ : 0 < (χ H).re), rootSpace h χ).comap I
  have hle : S.toSubmodule ≤ LinearMap.ker f := by
    rw [congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := S)),
      LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ y hy ↦ ?_
    by_cases hy0 : y = 0
    · rw [hy0]
      exact (LinearMap.ker f).zero_mem
    have hir : I y ∈ rootSpace h χ :=
      (map_genWeightSpace_le I) (LieSubmodule.mem_map_of_mem hy.2)
    have hp := positive_weight_re h H (χ := χ.toLinear)
      (fun he ↦ hy0 (hi (he.trans (map_zero i).symm))) hir hy.1
    refine test y χ.toLinear hy.1 hp ?_
    intro T
    apply hi
    rw [i.map_lie, hj, map_smul]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hir T
  exact fun Y hY ↦ hle (show Y ∈ S from hY)

end ClassicalFPP
