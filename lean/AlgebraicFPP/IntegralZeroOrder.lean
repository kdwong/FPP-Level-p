import AlgebraicFPP.IntegralRowOrder

/-! Ordering of the ordinary parameter in the case of zero grading. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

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

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

namespace IntegralCartan

variable (F : IntegralCartan C e f α β)
    (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (integralRows e α β))
    (Λ : Q.C.DominantRealParameter)

local notation "c" => integralContents α β ε δ
local notation "T" => ABPTV.theorem23 P


include F hε hδ hX hlow hμ in
theorem indefinite_at_zero
    (he : EvenCoordinates C e f α β)
    (he' : EvenCoordinates C (swapRows e) (swapFull f) β α)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hz : ∀ i, (c) i = 0)
    (ho : OrderedSigns hα hβ e f X μ Λ.val.val)
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  unfold OrderedSigns at ho
  by_cases hd : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε
  · rw [dif_pos hd] at ho
    refine F.indefinite hε hδ hα hβ hd hX hlow hμ H hH Λ hχ hgood
      (F.series_of_blocks hα hβ hε hδ hd hX hlow hμ Λ he H hH hχ ?_) hno hout
    rw [BlockSeries,if_pos hz]
    exact ho
  rw [dif_neg hd] at ho
  have hz' : ∀ i, integralContents β α δ ε i = 0 := by
    rintro ((i|j)|k)
    · exact hz (.inl (.inr i))
    · exact hz (.inl (.inl j))
    rfl
  have hm : D.IsHighestWeight μ (integralRows (swapRows e) β α) := by
    rw [swap_integralRows]
    exact hμ
  refine F.swap.indefinite hδ hε hβ hα (le_of_not_ge hd) hX hlow hm H hH Λ hχ hgood
    (F.swap.series_of_blocks hβ hα hδ hε (le_of_not_ge hd) hX hlow hm Λ he' H hH hχ ?_) hno hout
  rw [BlockSeries,if_pos hz']
  exact ho

end IntegralCartan
end ClassicalFPP.SectionSix
