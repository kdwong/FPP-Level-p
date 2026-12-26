import ClassicalFPP.FiniteDirectSumCompleteReducibility

/-! A one-dimensional joint weight space generates an irreducible constituent under complete reducibility. -/

noncomputable section
open LieAlgebra LieModule

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

universe v
variable {g J : Type*} [LieRing g] [LieAlgebra ℂ g]
variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V]

/-- In a completely reducible cyclic module, a generator spanning its
joint weight space forces irreducibility. -/
theorem lieIrreducible_of_cyclic_joint_weight_line
    (h : TauCeti.HasInvariantOutsideIrreducible.{v} ℂ g)
    (H : J → g) (χ : J → ℂ) (u : V) (hu : u ≠ 0)
    (hgen : LieSubmodule.lieSpan ℂ g {u} = ⊤)
    (hweight : ∀ j, ⁅H j, u⁆ = χ j • u)
    (hline : ∀ w : V, (∀ j, ⁅H j, w⁆ = χ j • w) → ∃ a : ℂ, w = a • u) :
    LieModule.IsIrreducible ℂ g V := by
  letI : Nontrivial V := nontrivial_of_ne u 0 hu
  apply LieModule.IsIrreducible.mk
  intro S hS
  obtain ⟨p, hpS, hpId, hpLie⟩ :=
    TauCeti.HasInvariantOutsideIrreducible.exists_equivariant_projection h S
  let F : V →ₗ⁅ℂ,g⁆ V := { p with map_lie' := fun {x m} ↦ hpLie x m }
  have hFu : F u ≠ 0 := by
    intro hz
    have hker : F.ker = ⊤ :=
      TauCeti.eq_top_of_mem_of_lieSpan_singleton_eq_top hz hgen
    apply hS
    apply (LieSubmodule.eq_bot_iff S).mpr
    intro w hw
    have hwker : w ∈ F.ker := hker.symm ▸ LieSubmodule.mem_top w
    exact (hpId w hw).symm.trans hwker
  have hFw (j : J) : ⁅H j, F u⁆ = χ j • F u := by
    rw [← F.map_lie, hweight, map_smul]
  obtain ⟨a, ha⟩ := hline (F u) hFw
  have ha0 : a ≠ 0 := by
    intro hz
    exact hFu (ha.trans (by rw [hz, zero_smul]))
  have huS : u ∈ S := by
    apply (S.toSubmodule.smul_mem_iff ha0).mp
    have hm : F u ∈ S := hpS u
    exact ha ▸ hm
  exact TauCeti.eq_top_of_mem_of_lieSpan_singleton_eq_top huS hgen

/-- A nonzero vector spanning a joint weight space generates an
irreducible Lie submodule when complete reducibility holds. -/
theorem lieSpan_irreducible_of_joint_weight_line
    (h : TauCeti.HasInvariantOutsideIrreducible.{v} ℂ g)
    (H : J → g) (χ : J → ℂ) (u : V) (hu : u ≠ 0)
    (hweight : ∀ j, ⁅H j, u⁆ = χ j • u)
    (hline : ∀ w : V, (∀ j, ⁅H j, w⁆ = χ j • w) → ∃ a : ℂ, w = a • u) :
    LieModule.IsIrreducible ℂ g (LieSubmodule.lieSpan ℂ g {u}) := by
  let S := LieSubmodule.lieSpan ℂ g ({u} : Set V)
  let uS : S := ⟨u, LieSubmodule.subset_lieSpan rfl⟩
  apply lieIrreducible_of_cyclic_joint_weight_line h H χ uS
  · exact fun hz ↦ hu (congrArg Subtype.val hz)
  · exact TauCeti.lieSpan_singleton_eq_top_of_lieSpan_eq rfl
  · intro j
    exact Subtype.ext (hweight j)
  · intro w hw
    obtain ⟨a, ha⟩ := hline (w : V) (fun j ↦ congrArg Subtype.val (hw j))
    exact ⟨a, Subtype.ext ha⟩

end ClassicalFPP
