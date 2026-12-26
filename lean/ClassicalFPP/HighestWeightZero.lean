import ClassicalFPP.SectionFiveHighestEquivalence

/-! The irreducible highest-weight representation of weight zero is trivial. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

/-- Highest-weight uniqueness identifies an irreducible zero-highest-weight
representation with the trivial representation, with its prescribed normalization. -/
theorem exists_linearEquiv_of_highestWeight_zero
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [LieModule.IsIrreducible ℂ g V]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) (v : V)
    (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) 0 v) :
    ∃ e : V ≃ₗ[ℂ] ℂ, e v = 1 ∧ ∀ (X : g) (w : V), e ⁅X, w⁆ = 0 := by
  let z : g →ₗ⁅ℂ⁆ Module.End ℂ ℂ := 0
  letI : LieRingModule g ℂ := LieRingModule.compLieHom _ z
  letI : LieModule ℂ g ℂ := LieModule.compLieHom _ z
  letI : LieModule.IsIrreducible ℂ g ℂ := by
    apply LieModule.IsIrreducible.mk
    intro N hN
    apply LieSubmodule.toSubmodule_injective
    exact (eq_bot_or_eq_top N.toSubmodule).resolve_left
      (fun he ↦ hN (LieSubmodule.toSubmodule_injective he))
  have hw : IsHighestWeightVector h (positiveRootSubalgebra h H) 0 (1 : ℂ) := by
    refine ⟨one_ne_zero, ?_, ?_⟩
    · apply (LieModule.mem_weightSpace _ _).mpr
      intro A
      change (0 : ℂ) = (0 : ℂ) • 1
      simp
    · intro X _
      rfl
  obtain ⟨e, he⟩ := SectionFive.exists_lieModuleEquiv_of_same_root_highestWeight h H hreg 0 v 1 hv hw
  refine ⟨e.toLinearEquiv, he, ?_⟩
  intro X w
  exact e.map_lie X w

end ClassicalFPP
