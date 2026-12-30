import AlgebraicFPP.FineParameter
import AlgebraicFPP.IntegralCartan
import AlgebraicFPP.RadicalCoordinate

/-! The two character statements used for an even residual string. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionThree IntegralDatum

variable {a b ε δ : ℕ} {A₀ g₀ B : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {f : Basis (FullIndex a b ε δ) ℂ (Dual ℂ Q.C.h)}
  {α : Weight a} {β : Weight b} {X : HC.{0} ρP.pair} {μ : CompactType A₀}

local notation "Idx" => FullIndex a b ε δ


local notation "c" => integralContents α β ε δ

/-- At zero content an ambient parameter has a zero entry. At
nonzero content the fine parameter and the nilradical half-sum
vanish at a common entry. -/
def CoordinateVanishing (C : BottomLayerCartan D Q)
    (f : Basis (FullIndex a b ε δ) ℂ (Dual ℂ Q.C.h))
    (α : Weight a) (β : Weight b) (ζ : Dual ℂ D.h) : Prop :=
  ((∀ i, integralContents α β ε δ i = 0) →
    ∀ (Y : Representations.{0} P.pairCoordinates) (τ : CompactType A₀), τ.Occurs Y.coaction →
      D.IsHighestWeight τ ζ → ∀ x : Dual ℂ Q.C.h,
      HasInfinitesimalCharacter Y.action (Q.C.centralCharacter x) → ∃ i, f.repr x i = 0) ∧
  (∀ {Y : HC.{0} ρP.pair} (Z : ABPTV.BottomLayerInput C Y) (h23 : ABPTV.Theorem23Statement P),
    Z.weight = ζ → (∀ i, (f i Q.grading).re = integralContents α β ε δ i) →
      ∃ i, f.repr (C.fineParameter Z h23) i = 0 ∧ f.repr Q.rhoU i = 0)

/-- Interchanging the rows reindexes both conclusions. -/
theorem CoordinateVanishing.swap {ζ : Dual ℂ D.h} (h : CoordinateVanishing C f α β ζ) :
    CoordinateVanishing C (swapFull f) β α ζ := by
  constructor
  · intro hz Y τ ho hτ x hχ
    apply swapFull_zero
    apply h.1 _ Y τ ho hτ x hχ
    intro i
    have hx := hz (swapIndex a b ε δ i)
    rcases i with (i|i)|z <;> exact hx
  intro Y Z h23 he hg
  have hg' : ∀ i, (f i Q.grading).re = (c) i := by
    intro i
    have hx := hg (swapIndex a b ε δ i)
    rw [swapFull,Basis.reindex_apply,Equiv.symm_apply_apply] at hx
    rcases i with (i|i)|z <;> exact hx
  obtain ⟨i,hi,hr⟩ := h.2 Z h23 he hg'
  exact ⟨swapIndex a b ε δ i,by simpa only [swapFull,Basis.repr_reindex_apply,
    Equiv.symm_apply_apply] using And.intro hi hr⟩

/-- Only a strictly positive residual even string requires this
additional vanishing argument. -/
def EvenCoordinates (C : BottomLayerCartan D Q)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (f : Basis (FullIndex a b ε δ) ℂ (Dual ℂ Q.C.h))
    (α : Weight a) (β : Weight b) : Prop :=
  ε = 0 → δ = 0 → 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε →
    2 * retainedRank β (zeroLength α) ε δ + δ < 2 * zeroLength α + ε →
      CoordinateVanishing C f α β (integralRows e α β)

theorem CoordinateVanishing.fine_zero (h : CoordinateVanishing C f α β (integralRows e α β))
    (F : IntegralCartan C e f α β) (hg : ∀ i, (f i Q.grading).re = (c) i)
    (Z : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
    (he : Z.weight = integralRows e α β) (hz : ∃ j, (c) j = 0) :
    ∃ i, (c) i = 0 ∧ (f.repr (C.fineParameter Z h23) i).re = 0 := by
  obtain ⟨i,hi,hr⟩ := h.2 Z h23 he hg
  obtain ⟨j,hj⟩ := hz
  have hn : 0 ≤ (c) i := by
    rcases i with (i|i)|z
    · exact le_max_left _ _
    · exact le_max_left _ _
    exact le_rfl
  refine ⟨i,?_,congrArg Complex.re hi⟩
  apply le_antisymm _ hn
  by_contra! hp
  have hpos := positive_rhoU_coordinate Q f F.roots Q.grading (fun _ h ↦ h)
    (i := i) (j := j) (by rwa [hg]) (by rwa [hg])
  rw [hr] at hpos
  exact lt_irrefl _ hpos

end ClassicalFPP.SectionSix
