import AlgebraicFPP.IntegralBlockSeries
import AlgebraicFPP.IntegralReindex

/-! The remaining ordinary induction question after the positive
unitary factors have been estimated in either order of the two rows. -/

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
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (integralRows e α β))
    (Λ : Q.C.DominantRealParameter)

local notation "c" => integralContents α β ε δ
local notation "T" => ABPTV.theorem23 P


variable (I : ABPTV.BottomLayerInput C X)
local notation "v₀" => (fun i ↦ (f.repr (C.fineParameter I (T)) i).re)

include F hα hε hδ hlow hμ in
theorem indefinite_of_ordinary_signs (heven : EvenCoordinates C e f α β)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hw : I.weight = integralRows e α β)
    (hg : ∀ i, (f i Q.grading).re = (c) i)
    (hs : SymmetricDifferences (c) (fun i ↦ (v₀) i - (c) i))
    (est : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) →
      ∀ {m : ℕ}, m % 2 = (ε + δ) % 2 → PositiveEstimates m (c) (v₀))
    (ho : OrdinarySigns e X μ (T) hβ hdim (v₀))
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  have hz := F.compact_zero_at_selected hα hβ hε hδ hdim Λ heven H hH hχ I hw hg
  obtain ⟨ν,ord,hv⟩ := OrdinarySigns.of_symmetry hα hβ hε hδ hdim hs hz ho
  refine F.at_selected_of_estimates hε hδ hα hβ hdim ν hlow hμ H hH Λ hχ I
    hg hv hgood est ?_ hno hout
  intro J hJ
  exact (ord ⟨J,hJ⟩).realizes hα hε hδ hlow hμ (retainedDatum_shape hβ hdim ν) hJ

end IntegralCartan
end ClassicalFPP.SectionSix
