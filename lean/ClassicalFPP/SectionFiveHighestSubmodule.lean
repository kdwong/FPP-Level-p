import ClassicalFPP.SectionSevenCyclicHighest
import ClassicalFPP.SectionFiveVermaIrreducible
import ClassicalFPP.SectionFiveMinusculeVerma

/-! A highest vector in a finite symplectic module generates an irreducible submodule. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "P" => minusculePositiveAlgebra n
private local instance : Module.Finite ℂ 𝔤 := inferInstance
private local instance : LieModule.IsTriangularizable ℂ 𝔥 𝔤 := inferInstance

theorem isIrreducible_of_cyclic_symplectic_highest
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule 𝔤 M] [LieModule ℂ 𝔤 M]
    (χ : Module.Dual ℂ 𝔥) (v : M) (hv : IsHighestWeightVector 𝔥 P χ v)
    (hgen : LieSubmodule.lieSpan ℂ 𝔤 {v} = ⊤) : LieModule.IsIrreducible ℂ 𝔤 M := by
  obtain ⟨_, _, H, _, _, hreg, hpos⟩ := exists_minusculePositiveAlgebra n
  let C : PositiveCartan 𝔤 := { h := 𝔥, positiveElement := H, regular := hreg }
  rw [hpos] at hv
  exact SectionSeven.cyclic_simple C χ v hv hgen

theorem isIrreducible_lieSpan_symplectic_highest
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule 𝔤 M] [LieModule ℂ 𝔤 M]
    (χ : Module.Dual ℂ 𝔥) (v : M) (hv : IsHighestWeightVector 𝔥 P χ v) :
    LieModule.IsIrreducible ℂ 𝔤 (LieSubmodule.lieSpan ℂ 𝔤 {v}) := by
  let S := LieSubmodule.lieSpan ℂ 𝔤 {v}
  let w : S := ⟨v, LieSubmodule.subset_lieSpan rfl⟩
  have hw : IsHighestWeightVector 𝔥 P χ w := by
    refine ⟨fun hz ↦ hv.1 (congrArg Subtype.val hz),
      (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
    · intro Y
      exact Subtype.ext ((LieModule.mem_weightSpace _ _).mp hv.2.1 Y)
    · intro X hX
      exact Subtype.ext (hv.2.2 X hX)
  exact isIrreducible_of_cyclic_symplectic_highest χ w hw
    (TauCeti.lieSpan_singleton_eq_top_of_lieSpan_eq rfl)

end ClassicalFPP.SectionFive
