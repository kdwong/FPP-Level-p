import AlgebraicFPP.IntegralCoveredTransfer
import AlgebraicFPP.OrthogonalAction
import AlgebraicFPP.HCTheorem23
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import AlgebraicFPP.IntegralCases
import ClassicalFPP.SectionSixOrdinaryData

/-! Inducing families for the ordered integral rows. The
exponents and the retained interval are attached to the actual
lowest type. In the zero-grading case no induction in stages is
used. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 540000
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

/-- The retained group together with its positive unitary factors.
If there is an admissible deformation, a single ordinary family
supplies all of its columns and their normalized intertwining operators. -/
def Series (F : IntegralCartan C e f α β) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (integralRows e α β)) : Prop :=
  ∃ ν : Exponents (smallRow β (zeroLength α) ε δ) δ,
    let R := retainedDatum hβ hdim ν
    ((∃ J, R.Admissible J) → R.OrdinarySeries e X μ (ABPTV.theorem23 P) α β ε δ) ∧
    if ∀ i, integralContents α β ε δ i = 0 then
      ∃ x, HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter x) ∧
        RetainedSpectrum α β ε δ R (fun i ↦ (f.repr x i).re)
    else
      ∃ (hdom : C.Dominant (fun _ ↦ True) (integralRows e α β + (2 : ℂ) • D.rho))
        (hg : ∀ i, (f i Q.grading).re = integralContents α β ε δ i),
        let I := F.input hdom hg hX hlow hμ
        let ψ := C.fineParameter I (ABPTV.theorem23 P)
        let v := fun i ↦ (f.repr ψ i).re
        RetainedSpectrum α β ε δ R v ∧
        ∀ i, 0 < integralContents α β ε δ i →
          ∃ T : PositiveChain α β ε δ v, T.Contains i ∧ T.Covered e X μ (ABPTV.theorem23 P)

/-- Indefiniteness for a module with these inducing families.
The positive and zero contents are treated in the same Cartan
coordinates. -/
theorem indefinite (F : IntegralCartan C e f α β)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (integralRows e α β))
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (hs : F.Series hβ hdim hX hlow hμ)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨ν,ordinary,h⟩ := hs
  let R := retainedDatum hβ hdim ν
  have ho : ∀ J, R.Admissible J → ∃ T : R.Column J, T.Realization e X μ (ABPTV.theorem23 P) α β ε δ :=
    fun J hJ ↦ (ordinary ⟨J, hJ⟩).realizes hα hε hδ hlow hμ (retainedDatum_shape hβ hdim ν) hJ
  by_cases hz : ∀ i, integralContents α β ε δ i = 0
  · rw [if_pos hz] at h
    obtain ⟨x,hx,hs⟩ := h
    exact F.at_zero hε hδ hα hβ hdim ν hX hlow hμ H hH Λ hχ hz x hx hs ho hout
  rw [if_neg hz] at h
  obtain ⟨hd,hg,hsp,hp⟩ := h
  let I := F.input hd hg hX hlow hμ
  exact F.at_selected hε hδ hα hβ hdim ν hlow hμ H hH Λ hχ I hg hsp hgood hp ho hno hout

end IntegralCartan
end ClassicalFPP.SectionSix
