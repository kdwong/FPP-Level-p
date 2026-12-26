import ClassicalFPP.SectionSevenMinuscule
import ClassicalFPP.HighestWeightLine

/-! All weight spaces of an irreducible spin module in type D lie
in the doubled lattice. -/

noncomputable section
open scoped Classical
open LieAlgebra LieModule Module Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

def lattice (e : Basis (Fin r) ℂ M) : AddSubgroup M where
  carrier := Set.range (halfRow e)
  add_mem' := by
    rintro a b ⟨u,rfl⟩ ⟨v,rfl⟩
    refine ⟨u+v,e.repr.injective ?_⟩
    ext i
    simp [add_div]
  zero_mem' := by
    refine ⟨0,e.repr.injective ?_⟩
    ext i
    simp
  neg_mem' := by
    rintro a ⟨u,rfl⟩
    refine ⟨-u,e.repr.injective ?_⟩
    ext i
    simp [neg_div]

theorem lattice_basis (e : Basis (Fin r) ℂ M) (i : Fin r) : e i ∈ lattice e := by
  refine ⟨fun j ↦ if i = j then 2 else 0,e.repr.injective ?_⟩
  ext j
  by_cases h : i = j
  · subst j
    norm_num
  simp [h, Ne.symm h]

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    {h : LieSubalgebra ℂ g} [h.IsCartanSubalgebra] {H : h}
    {e : Basis (Fin r) ℂ (Dual ℂ h)} [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V]

namespace StandardD
variable (D : StandardD h e H)

include D

theorem root_integral (a : Dual ℂ h) (ha : rootSpace h (a : h → ℂ) ≠ ⊥) :
    a ∈ lattice e := by
  by_cases hz : a = 0
  · rw [hz]
    exact (lattice e).zero_mem
  obtain ⟨i,j,_,rfl | rfl | rfl⟩ := D.root_coordinates ha hz
  · exact (lattice e).sub_mem (lattice_basis e i) (lattice_basis e j)
  · exact (lattice e).add_mem (lattice_basis e i) (lattice_basis e j)
  exact (lattice e).neg_mem ((lattice e).add_mem (lattice_basis e i) (lattice_basis e j))

theorem weight_span [LieModule.IsIrreducible ℂ g V]
    {lam : Fin r → ℤ} {v : V}
    (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) (halfRow e lam) v) :
    (⨆ w, (LieModule.weightSpace V (fun Y : h ↦ halfRow e w Y)).toSubmodule) = ⊤ := by
  let S := ⨆ w, (LieModule.weightSpace V (fun Y : h ↦ halfRow e w Y)).toSubmodule
  let n := positiveRootSubalgebra h (-H)
  have stable (X : g) (hX : X ∈ n) : S ≤ S.comap (LieModule.toEnd ℂ g V X) := by
    refine iSup_le fun w u hu ↦ ?_
    let f : g →ₗ[ℂ] V :=
      { toFun Y := ⁅Y,u⁆
        map_add' Y Z := add_lie Y Z u
        map_smul' c Y := smul_lie c Y u }
    have le : n.toSubmodule ≤ S.comap f := by
      change (⨆ a : Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re),
        rootSpace h (a : h → ℂ)).toSubmodule ≤ _
      simp only [LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun a ↦ iSup_le fun _ Y hY ↦ ?_
      by_cases ha : rootSpace h (a : h → ℂ) = ⊥
      · have he : Y = 0 := by
          have hh : Y ∈ rootSpace h (a : h → ℂ) := hY
          rwa [ha, LieSubmodule.mem_bot] at hh
        exact he.symm ▸ (S.comap f).zero_mem
      obtain ⟨z,hz⟩ := (lattice e).add_mem (D.root_integral a ha)
        (show halfRow e w ∈ lattice e from ⟨w,rfl⟩)
      change ⁅Y,u⁆ ∈ S
      apply Submodule.mem_iSup_of_mem z
      apply (LieModule.mem_weightSpace _ _).mpr
      intro Z
      have huZ := (LieModule.mem_weightSpace _ _).mp hu Z
      change ⁅Z.val,u⁆ = halfRow e w Z • u at huZ
      change ⁅Z.val,⁅Y,u⁆⁆ = halfRow e z Z • ⁅Y,u⁆
      have hZY : ⁅Z.val,Y⁆ = a Z • Y := IsKilling.lie_eq_smul_of_mem_rootSpace hY Z
      rw [leibniz_lie, hZY, huZ, smul_lie,
        lie_smul, hz, LinearMap.add_apply, add_smul]
    exact le hX
  let N : LieSubmodule ℂ n V := { S with
    lie_mem := by
      intro X y hy
      exact stable X.val X.property hy }
  have hvN : v ∈ N := Submodule.mem_iSup_of_mem lam hv.2.1
  have hle : (LieSubmodule.lieSpan ℂ n {v}).toSubmodule ≤ S :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hvN)
  rw [lieSpan_eq_top_of_complementary_eigenvector n (nonnegativeRootSubalgebra h H)
    (negative_sup_nonnegative_rootSubalgebra_eq_top h H) v hv.1 (D.top hv).line] at hle
  exact top_unique hle

theorem regular_root (a : h.root) : (a.val H).re ≠ 0 := by
  intro he
  have h₀ := D.regular a.val.toLinear a.val.genWeightSpace_ne_bot he
  have hn : a.val.IsNonZero := h.isNonZero_coe_root a
  exact hn (by
    change (a.val : h → ℂ) = 0
    exact congrArg DFunLike.coe h₀)

end StandardD
end ClassicalFPP.SectionSeven
