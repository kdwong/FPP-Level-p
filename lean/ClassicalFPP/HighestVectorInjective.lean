import ClassicalFPP.SectionFiveTensorHighest

/-! Reflection of a highest-weight vector along an injective Lie-module map. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

/-- If an injective Lie-module map sends a vector to a highest-weight vector,
then the original vector has the same highest weight. -/
theorem highestWeightVector_of_injective_lieHom
    {g M N : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup M] [Module ℂ M] [LieRingModule g M] [LieModule ℂ g M]
    [AddCommGroup N] [Module ℂ N] [LieRingModule g N] [LieModule ℂ g N]
    (h p : LieSubalgebra ℂ g) (χ : Module.Dual ℂ h)
    (f : M →ₗ⁅ℂ,g⁆ N) (hf : Function.Injective f) (v : M)
    (hv : IsHighestWeightVector h p χ (f v)) :
    IsHighestWeightVector h p χ v := by
  refine ⟨fun hz ↦ hv.1 (by rw [hz, map_zero]),
    (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
  · intro H
    apply hf
    calc
      f ⁅(H : g), v⁆ = ⁅(H : g), f v⁆ := f.map_lie _ _
      _ = χ H • f v := (LieModule.mem_weightSpace _ _).mp hv.2.1 H
      _ = f (χ H • v) := (f.map_smul _ _).symm
  · intro X hX
    apply hf
    calc
      f ⁅X, v⁆ = ⁅X, f v⁆ := f.map_lie _ _
      _ = 0 := hv.2.2 X hX
      _ = f 0 := (map_zero f).symm
