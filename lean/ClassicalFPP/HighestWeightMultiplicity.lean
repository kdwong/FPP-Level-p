import ClassicalFPP.HighestWeightLine
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Multiplicity at most one from a cyclic weight vector and a one-dimensional weight space. -/

noncomputable section
open LieAlgebra LieModule Module

namespace ClassicalFPP

/-- Evaluation on a cyclic weight vector embeds the intertwining space
into the corresponding target weight space. If that weight space is a
nonzero line, the intertwining space has dimension at most one. -/
theorem lieModuleHom_finrank_le_one_of_weight_line
    {L V W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
    [Module.Finite ℂ V] [Module.Finite ℂ W]
    (h : LieSubalgebra ℂ L) (χ : Module.Dual ℂ h) (v : V)
    (hcyclic : LieSubmodule.lieSpan ℂ L {v} = ⊤)
    (hv : v ∈ LieModule.weightSpace V (χ : h → ℂ))
    (w : W) (hw : w ≠ 0)
    (hline : (LieModule.weightSpace W (χ : h → ℂ)).toSubmodule = ℂ ∙ w) :
    Module.finrank ℂ (V →ₗ⁅ℂ,L⁆ W) ≤ 1 := by
  let E : (V →ₗ⁅ℂ,L⁆ W) →ₗ[ℂ] (LieModule.weightSpace W (χ : h → ℂ)).toSubmodule :=
    { toFun := fun f ↦ ⟨f v, by
        apply (LieModule.mem_weightSpace _ _).mpr
        intro H
        change ⁅(H : L), f v⁆ = χ H • f v
        rw [← f.map_lie]
        exact (congrArg f ((LieModule.mem_weightSpace _ _).mp hv H)).trans (f.map_smul _ _)⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hinj : Function.Injective E := by
    intro f g he
    have hfg : f v = g v := congrArg Subtype.val he
    have hker : LieSubmodule.lieSpan ℂ L {v} ≤ (f - g).ker := by
      apply LieSubmodule.lieSpan_le.mpr
      exact Set.singleton_subset_iff.mpr (sub_eq_zero.mpr hfg)
    rw [hcyclic] at hker
    apply LieModuleHom.ext
    intro x
    have hx := hker (LieSubmodule.mem_top (x := x))
    change f x - g x = 0 at hx
    exact sub_eq_zero.mp hx
  have hdim : Module.finrank ℂ (LieModule.weightSpace W (χ : h → ℂ)).toSubmodule = 1 := by
    rw [hline]
    exact finrank_span_singleton hw
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq hdim

end ClassicalFPP
