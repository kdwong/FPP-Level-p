import ClassicalFPP.ExternalBottomLayer

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

/-- The full-parabolic identity clause of the exact Theorem 2.3 statement. -/
theorem fullParabolicBottomLayerStatement (P : CartanPair A₀ g₀) :
    FullParabolicBottomLayerStatement P := by
  intro W _ _ X D δ hδ
  refine ⟨X, rfl, Iff.rfl, hδ, ?_, ?_⟩
  · intro τ
    rfl
  · intro H
    exact ⟨H, rfl⟩

/-- The proper clause supplies the exact Theorem 2.3 interface by the
proved degree-zero identity in the full-parabolic case. -/
theorem theorem23Statement_of_proper (P : CartanPair A₀ g₀)
    (h : ProperParabolicBottomLayerStatement P) : Theorem23Statement P :=
  ⟨h, fullParabolicBottomLayerStatement P⟩

end ClassicalFPP
