import ClassicalFPP.ExternalBottomLayer

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B₁] [HopfAlgebra ℂ B₁]
  [CommRing B₂] [HopfAlgebra ℂ B₂] {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {Q₁ : ProperThetaStableParabolic P B₁} {Q₂ : ProperThetaStableParabolic P B₂}
  (C₁ : BottomLayerCartan D Q₁) (C₂ : BottomLayerCartan D Q₂)

/-- Compact dominance depends only on the original compact weight data. -/
theorem compactDominant_iff (μ : Module.Dual ℂ D.h) :
    C₁.compactDominant μ ↔ C₂.compactDominant μ := Iff.rfl

/-- The lambda-a projection is preserved when the positive restricted roots agree. -/
theorem isLambdaA_iff_of_root_equiv (e : Q₁.C.h.root ≃ Q₂.C.h.root)
    (hpos : ∀ α, Q₁.C.rootBase.IsPos α ↔ Q₂.C.rootBase.IsPos (e α))
    (hroot : ∀ α, C₁.root α = C₂.root (e α)) (μ ν : Module.Dual ℂ D.h) :
    C₁.IsLambdaA μ ν ↔ C₂.IsLambdaA μ ν := by
  have hd (η : Module.Dual ℂ D.h) :
      C₁.Dominant (fun _ ↦ True) η ↔ C₂.Dominant (fun _ ↦ True) η := by
    constructor
    · rintro ⟨hr, hh⟩
      refine ⟨hr, ?_⟩
      intro β _ hβ
      obtain ⟨α, rfl⟩ := e.surjective β
      rw [← hroot]
      exact hh α trivial ((hpos α).mpr hβ)
    · rintro ⟨hr, hh⟩
      refine ⟨hr, ?_⟩
      intro α _ hα
      rw [hroot]
      exact hh (e α) trivial ((hpos α).mp hα)
  have hr : C₁.rho (fun _ ↦ True) = C₂.rho (fun _ ↦ True) := by
    unfold rho
    congr 1
    simp only [Finset.sum_filter]
    exact Fintype.sum_equiv e _ _ (fun α ↦ by rw [← hpos α, ← hroot α])
  simp only [IsLambdaA, IsProjection, hd, hr]

end ClassicalFPP.BottomLayerCartan
