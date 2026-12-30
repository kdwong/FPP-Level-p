import ClassicalFPP.SectionEightRetainedWeights
import ClassicalFPP.SectionEightExtendsBlock

/-! The inclusion by zero of a retained isotropic summand. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.Retains
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g B A₁ g₁ : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {n d : ℕ} {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2} {t : ℤ}
  (L : Retains (Sites.ofWeight m hm hp) d t)
  (C : StarCoordinates D n) (C₁ : StarCoordinates D₁ d) (U : BottomLayerCartan D Q)


local notation "H₁" => L.compactRestriction C C₁

/-- The same indices are retained on each of the two isotropic subspaces. -/
def doubleIndex : Fin d ⊕ Fin d → Fin n ⊕ Fin n := Sum.map L.index L.index

theorem doubleIndex_injective : Function.Injective L.doubleIndex := by
  rintro (i|i) (j|j) <;> simp [doubleIndex,L.injective.eq_iff]

theorem doubleIndex_entry (H : D.h) (i : Fin d ⊕ Fin d) :
    diagonalEntries (C.coords H) (L.doubleIndex i) =
      diagonalEntries (C₁.coords ((H₁) H)) i := by
  rcases i with i|i <;>
    simp [doubleIndex,diagonalEntries,compactRestriction]

theorem coordinate_extension (i : Fin d) :
    ExtendsBlock L.doubleIndex (Matrix.diagonal (diagonalEntries (Pi.single i 1)))
      (Matrix.diagonal (diagonalEntries (Pi.single (L.index i) 1))) := by
  apply ExtendsBlock.diagonal_of_support L.doubleIndex_injective
  · rintro (k|k) <;> simp [doubleIndex,diagonalEntries,Pi.single_apply,L.injective.eq_iff]
  rintro (k|k) hk
  · refine ⟨.inl i,?_⟩
    by_cases h : k = L.index i
    · subst k; rfl
    simp [diagonalEntries,Pi.single_apply,h] at hk
  · refine ⟨.inr i,?_⟩
    by_cases h : k = L.index i
    · subst k; rfl
    simp [diagonalEntries,Pi.single_apply,h] at hk

variable {S : Type} [LieRing S] [LieAlgebra ℂ S]
  (e : ((ℂ ⊗[ℝ] g₁) × S) ≃ₗ⁅ℂ⁆ Q.l)

/-- The first ideal acts on the retained isotropic summand and is
zero on its orthogonal complement. -/
def OnRetainedBlock : Prop :=
  ∀ X, ExtendsBlock L.doubleIndex (C₁.phi X).val (C.phi (e (X,0)).val).val

end ClassicalFPP.SectionEight.Retains
