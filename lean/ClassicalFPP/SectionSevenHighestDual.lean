import ClassicalFPP.SectionSevenRootQuotient

/-! The normalized lowest coefficient of a highest-weight module. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFive
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (C : PositiveCartan g)
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "P" => positiveRootSubalgebra C.h C.positiveElement
local notation "B" => nonnegativeRootSubalgebra C.h C.positiveElement
local notation "N" => positiveRootSubalgebra C.h (-C.positiveElement)

open TauCeti.UniversalEnvelopingAlgebra

variable {C} {χ : Module.Dual ℂ C.h}
  {M : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
  [LieRingModule g M] [LieModule ℂ g M] [LieModule.IsIrreducible ℂ g M]

theorem highest_dual {v : M} (hv : IsHighestWeightVector C.h (P) χ v) :
    ∃ l : Module.Dual ℂ M, l v = 1 ∧ IsHighestWeightVector C.h (N) (-χ) l ∧
      LieSubmodule.lieSpan ℂ (P) {l} = ⊤ := by
  obtain ⟨D⟩ := RootQuotient.exists_of_highest (C := C) hv
  let _ := asLieRingModule ℂ g D.space
  let _ := asLieModule ℂ g D.space
  obtain ⟨e,he⟩ := D.equivalence hv
  have hc : IsCompl (N).toSubmodule (B).toSubmodule := by
    simpa only [neg_neg] using isCompl_positive_nonpositive_rootSubalgebra C.h (-C.positiveElement)
  have hstable := induced_simpleRoot_power_borel_stable C.h C.positiveElement C.regular
    C.rootBase C.rootBase_isPos_iff χ D.m D.hm (B) D.hb D.hp D.d D.hd D.hdp
    (fun i ↦ (D.F i : g)) (fun i ↦ (D.root i).2)
  obtain ⟨a, h₀, ha, hb⟩ := exists_verma_quotient_lowest_coefficient C.h (B) D.hb
    C.positiveElement hc D.d χ D.hd D.F D.m hstable
  let l := a.comp e.symm.toLinearEquiv.toLinearMap
  have h1 : l v = 1 := by
    change a (e.symm v) = 1
    rw [← he, e.symm_apply_apply]
    exact h₀
  have hne : l ≠ 0 := fun h ↦ zero_ne_one (by simpa only [h, LinearMap.zero_apply] using h1)
  have hH (Y : C.h) (x) : l ⁅(Y : g), x⁆ = χ Y • l x := by
    change a (e.symm.toLieModuleHom ⁅(Y : g), x⁆) = _
    rw [e.symm.map_lie]
    exact ha Y (e.symm x)
  have hN (X : N) (x) : l ⁅(X : g), x⁆ = 0 := by
    change a (e.symm.toLieModuleHom ⁅(X : g), x⁆) = 0
    rw [e.symm.map_lie]
    exact hb X (e.symm x)
  refine ⟨l, h1, ⟨hne, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩,
    coefficient_dual_positive_cyclic C.h C.positiveElement C.regular χ l hne hH hN⟩
  · intro Y
    apply LinearMap.ext
    intro x
    change -l ⁅(Y : g), x⁆ = -(χ Y) • l x
    rw [hH, neg_smul]
  intro X hX
  apply LinearMap.ext
  intro x
  change -l ⁅X, x⁆ = 0
  rw [hN ⟨X,hX⟩, neg_zero]

end ClassicalFPP.SectionSeven
