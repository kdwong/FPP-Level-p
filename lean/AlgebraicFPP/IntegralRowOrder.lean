import AlgebraicFPP.IntegralOrdinaryCriterion

/-! Order the rows only for the residual ordinary induction.
The unitary factors are estimated in the original compact coordinates. -/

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
    (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (integralRows e α β))
    (Λ : Q.C.DominantRealParameter)

local notation "c" => integralContents α β ε δ
local notation "T" => ABPTV.theorem23 P


local notation "coord₁" x:arg => (fun i ↦ (f.repr x i).re)
local notation "coord₂" x:arg => (fun i ↦ ((swapFull f).repr x i).re)

def OrderedSigns (hα : Antitone α) (hβ : Antitone β)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (f : Basis (FullIndex a b ε δ) ℂ (Dual ℂ Q.C.h))
    (X : HC.{0} ρP.pair) (μ : CompactType A₀) (x : Dual ℂ Q.C.h) : Prop :=
  if hd : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε then
    OrdinarySigns e X μ (T) hβ hd (fun i ↦ (f.repr x i).re)
  else
    OrdinarySigns (swapRows e) X μ (T) hα (le_of_not_ge hd)
      (fun i ↦ ((swapFull f).repr x i).re)

variable (I : ABPTV.BottomLayerInput C X)
local notation "ψ" => C.fineParameter I (T)

include F hε hδ hlow hμ in
theorem indefinite_at_selected
    (he : EvenCoordinates C e f α β)
    (he' : EvenCoordinates C (swapRows e) (swapFull f) β α)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hw : I.weight = integralRows e α β)
    (hg : ∀ i, (f i Q.grading).re = (c) i)
    (hb : PositiveBlockFactors e X μ (T) α β ε δ (coord₁ (ψ)))
    (ho : OrderedSigns hα hβ e f X μ (ψ))
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  have hu {m : ℕ} (hpar : m % 2 = (ε + δ) % 2) :=
    positive_estimates_of_covered (e := e) (X := X) (h23 := ABPTV.theorem23 P)
      (v := coord₁ (ψ)) F.real F.rule hα hβ hμ hlow H hH hε hδ hpar hb.chains
  unfold OrderedSigns at ho
  by_cases hd : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε
  · rw [dif_pos hd] at ho
    refine F.indefinite_of_ordinary_signs hα hβ hε hδ hd hlow hμ Λ I he H hH hχ hw hg
      hb.symmetric ?_ ho hgood hno hout
    intro hn m hm
    exact hu hm hn
  rw [dif_neg hd] at ho
  let σ := swapIndex a b ε δ
  have hc : ∀ i, integralContents β α δ ε (σ i) = (c) i := by
    rintro ((i|j)|k) <;> rfl
  have hv : ∀ i, (coord₂ (ψ)) (σ i) = (coord₁ (ψ)) i := by
    intro i
    dsimp only [swapFull,σ]
    rw [Basis.repr_reindex_apply, Equiv.symm_apply_apply]
  have hm : D.IsHighestWeight μ (integralRows (swapRows e) β α) := by
    rw [swap_integralRows]
    exact hμ
  refine F.swap.indefinite_of_ordinary_signs hβ hα hδ hε (le_of_not_ge hd) hlow hm Λ I
    he' H hH hχ ?_ ?_ (SymmetricDifferences.reindex σ hc hv hb.symmetric) ?_ ho hgood hno hout
  · rwa [swap_integralRows]
  · intro j
    obtain ⟨i,rfl⟩ := σ.surjective j
    rw [hc]
    dsimp only [swapFull,σ]
    rw [Basis.reindex_apply,Equiv.symm_apply_apply,hg]
  intro hn m hpar
  rw [Nat.add_comm δ ε] at hpar
  exact PositiveEstimates.reindex σ hc hv (hu hpar hn)

end IntegralCartan
end ClassicalFPP.SectionSix
