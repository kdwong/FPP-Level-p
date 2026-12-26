import ClassicalFPP.SectionSevenTailWeights
import ClassicalFPP.SectionSevenLineTensor

/-! The highest weights on the shorter factor of a zero block
and their changes in the two ambient rows. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false
namespace ClassicalFPP.SectionSeven

variable {a b ε δ r s : ℕ} {α : Weight a} {β : Weight b}
  {A₀ A₁ g₀ g₁ B : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {Q₁ : ProperThetaStableParabolic P₁ B} (C₁ : BottomLayerCartan D₁ Q₁)
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {f : Basis (Fin r ⊕ Fin s) ℂ (Dual ℂ D₁.h)}
  {p : D.h →ₗ[ℂ] D₁.h} {hr : r ≤ a} {hs : s ≤ b}

/-- For equal dimensions the role of the shorter row is decided
by the exterior predecessor, before restricting to the zero block. -/
abbrev RetainedTensor (f : Basis (Fin r ⊕ Fin s) ℂ (Dual ℂ D₁.h))
    (α : Weight a) (β : Weight b) (ε δ : ℕ) :=
  SpinTensor f 0 0 ε δ (Shorter α β ε δ) (Shorter β α δ ε)

include C₁ in
theorem retained_tensor_rows (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1) (h₁ : r = zeroRank α β ε δ) (h₂ : s = zeroRank β α δ ε)
    (π : TailProjection e f p hr hs)
    {allowed : CompactType A₁ → Prop} (T : RetainedTensor f α β ε δ allowed)
    {τ : CompactType A₁} (hτ : allowed τ)
    (hdom : ∀ w z, D₁.IsHighestWeight τ (shiftedRows f w z) →
      RowChamber ε (spinCoordinate w) ∧ RowChamber δ (spinCoordinate z)) :
    ∃ w z ψ, LineRows α β ε δ w z ∧ D₁.IsHighestWeight τ ψ ∧
      (ψ - spinRows f 0 0).comp p = shiftedRows e w z - spinRows e α β := by
  obtain ⟨u,v,h,hψ⟩ := SpinTensor.constituents C₁ T he hd (fun _ ↦ rfl) (fun _ ↦ rfl) hdom hτ
  have hu : r ≤ zeroLength α := h₁.trans_le (min_le_left _ _)
  have hv : s ≤ zeroLength β := h₂.trans_le (min_le_left _ _)
  rcases h with ⟨short,hv₁,hc₂⟩ | ⟨short,hc₁,hv₂⟩
  · obtain ⟨i,rfl,hi⟩ := hv₁.extend ha hr hu
    obtain ⟨j,rfl,hj⟩ := hc₂.extend hb hs hv
    refine ⟨_,_,_,.inl ⟨short,?_,hj⟩,hψ,π.shift α β 0 0 i j⟩
    rwa [← h₁]
  obtain ⟨i,rfl,hi⟩ := hc₁.extend ha hr hu
  obtain ⟨j,rfl,hj⟩ := hv₂.extend hb hs hv
  refine ⟨_,_,_,.inr ⟨short,hi,?_⟩,hψ,π.shift α β 0 0 i j⟩
  rwa [← h₂]

end ClassicalFPP.SectionSeven
