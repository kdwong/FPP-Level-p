import ClassicalFPP.SectionSevenCases
import ClassicalFPP.SectionSevenResidualWeights

/-! The ambient first noncompact level of the detecting type
in Lemma 7.3. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFive (ResidualPosition minusculeShift)
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3000
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing
variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {A₀ g V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [AddCommGroup V] [Module ℂ V]
  {P₀ : CartanPair A₀ g} {D : CompactWeightData P₀} {X : HarishChandraAction P₀ V}
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)) {μ : CompactType A₀}
  {h23 : Theorem23Statement P₀}
  {v : FullIndex a b ε δ → ℝ}

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem positive_excludes_indefinite (H : X.InvariantHermitianForm)
    (hp : H.PositiveOnFirstNoncompactLevel D) :
    ¬ IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  rintro ⟨_,_,w,hw,_,hn⟩
  have h : w ≠ 0 := by rintro rfl; simp at hn
  exact hn.not_ge (hp w hw h).le

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem raised_spin_weight (α : Weight a) (β : Weight b) (i : Fin a) :
    shiftedRows e (minusculeShift α (.inl i)) (fun j ↦ (β j : ℤ)) =
      spinRows e α β + e (.inl i) := by
  apply e.repr.injective
  ext k
  rw [map_add,Finsupp.add_apply,spin_rows_repr,Basis.repr_self,Finsupp.single_apply,
    shiftedRows,realCoordinateWeightMap_coefficients]
  rcases k with k | k
  · by_cases h : k = i
    · subst k
      simp [minusculeShift]
      ring
    simp [minusculeShift,h,Ne.symm h]
  simp

theorem Selected.ambient {h : ℝ} {U : Cut α β} {y : Fin (rank α β) → ℝ}
    {j : Fin (rank α β)} (sel : Selected U y h j)
    (hr : RealRows e) (rule : SpinVectorRule e 0 1)
    (hμ : D.IsHighestWeight μ (spinRows e α β)) (hlow : D.IsLowest X.compactAction μ)
    {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P₀ B}
    (C : BottomLayerCartan D Q) :
    let ψ := spinRows e α β + e (.inl (tailIndex U.size j))
    C.compactDominant ψ ∧
      ∃ τ, D.IsHighestWeight τ ψ ∧ D.IsNeighbor μ τ ∧
        τ.isotypic X.compactAction ≤ X.firstNoncompactLevel D := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := sel.neighbors
  obtain ⟨τ,hτ,hn⟩ := rule _ _ _ U.even U.odd hμ _ _ h₁ h₂
  rw [← raised_spin_weight]
  exact ⟨compactDominant_of_real_highest C (real_shiftedRows e hr C _ _) hτ,
    τ,hτ,hn,X.isotypic_le_firstNoncompactLevel D hlow (Or.inr hn)⟩

end ClassicalFPP.SectionSeven
