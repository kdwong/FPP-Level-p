import AlgebraicFPP.IntegralCoveredTransfer
import AlgebraicFPP.OrthogonalAction
import AlgebraicFPP.HCTheorem23
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import AlgebraicFPP.RelativeStages
import AlgebraicFPP.IntegralCartan
import AlgebraicFPP.IntegralMotion
import AlgebraicFPP.FineZero
import ClassicalFPP.SectionSixProposition62
import ClassicalFPP.SectionSixProposition64
import ClassicalFPP.SelectedRelativeIrreducible

/-! The integral argument for either order of the original
signature. The exponent data are those of the retained group.
Positive unitary factors are used only for a proper grading. -/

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

namespace IntegralCartan

open private ClassicalFPP.SectionSix.character_unique from AlgebraicFPP.IntegralMotion

variable (F : IntegralCartan C e f α β)
  (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
  (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
  (ν : Exponents (smallRow β (zeroLength α) ε δ) δ)
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
  (hμ : D.IsHighestWeight μ (integralRows e α β))
  (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
  (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)

local notation "datum" => retainedDatum hβ hdim ν
local notation "content₀" => integralContents α β ε δ
local notation "values" x => fun i ↦ (f.repr x i).re

include F hε hδ hα hX hlow hμ hH hχ in
/-- At zero grading the whole infinitesimal character is that
of the retained group. -/
theorem at_zero (hz : ∀ i, (content₀) i = 0)
    (x : Dual ℂ Q.C.h) (hx : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter x))
    (hs : RetainedSpectrum α β ε δ (datum) (values x))
    (ho : ∀ I, (datum).Admissible I → ∃ T : (datum).Column I,
      T.Realization e X μ (ABPTV.theorem23 P) α β ε δ)
    (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨hd,hv,_⟩ := matched_spectrum hα hβ hε hδ hdim ν (values x) hs
  have hzero : (datum).SplitZero := by
    apply split_zero_from_ambient hα hβ hε hδ hdim ν (values x) hs hz
    intro he hd'
    let : Nontrivial X.obj.V := hX.1
    obtain ⟨i,hi⟩ := F.odd he hd' x (hermitian_character_of_stableCartan C F.stable H hH Λ hχ x hx)
    exact ⟨i,congrArg Complex.re hi⟩
  have hr : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin ((datum).d % 2)) f := by
    rw [hd]
    exact F.roots
  rw [show (content₀) = fun _ ↦ 0 from funext hz] at hv
  obtain ⟨I,hI⟩ := whole_moving_lines Q.C f (datum) hr hzero Λ x
    (ClassicalFPP.SectionSix.character_unique (Y := X) hX Q.C x Λ hx hχ) hv hout
  exact proposition64 (e := e) (X := X) (h23 := ABPTV.theorem23 P) (R := retainedDatum hβ hdim ν)
    F.real F.rule hα hβ hdim hμ hlow H hH hI (ho I hI)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (I : ABPTV.BottomLayerInput C X)

local notation "ψ" => C.fineParameter I (ABPTV.theorem23 P)
local notation "v" => values (ψ)

include F hε hδ hα hlow hμ hH hχ in
/-- For the grading prescribed by the contents, a separation
would give a proper realization in the good range. The remaining
possibility supplies the columns to which Proposition 6.4 applies. -/
theorem at_selected_of_estimates
    (hg : ∀ i, (f i Q.grading).re = (content₀) i)
    (hs : RetainedSpectrum α β ε δ (datum) (v))
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (est : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) →
      ∀ {m : ℕ}, m % 2 = (ε + δ) % 2 → PositiveEstimates m (content₀) (v))
    (ho : ∀ J, (datum).Admissible J → ∃ T : (datum).Column J,
      T.Realization e X μ (ABPTV.theorem23 P) α β ε δ)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨hd,hv,_⟩ := matched_spectrum hα hβ hε hδ hdim ν (v) hs
  have he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin ((datum).d % 2)) f := by
    rw [hd]
    exact F.roots
  have hz : (datum).SplitZero := by
    intro hd' ho'
    obtain ⟨hl,hr',_⟩ := retained_dimensions hβ hε hδ hdim ν
    have he' : ε = 1 := by omega
    have hd'' : δ = 1 := by omega
    have hz₀ : ∃ i, (content₀) i = 0 := ⟨.inr (⟨0,by omega⟩,⟨0,by omega⟩),rfl⟩
    obtain ⟨i,hi,hv'⟩ := C.fine_zero_grade I (ABPTV.theorem23 P) F.stable f F.roots
      (F.odd he' hd'') (content₀) hv.nonneg hg hz₀ H hH Λ hχ
    obtain ⟨j,rfl⟩ := retained_of_zero hα hβ hdim i hi
    exact (matched_spectrum hα hβ hε hδ hdim ν (v) hs).2.2 hd' ho' ⟨j,hv'⟩
  obtain ⟨r,_,h⟩ := character_simpleViolation Q.C Λ (ψ)
    (C.fine_character_equality I (ABPTV.theorem23 P) Λ hχ) hout
  have hr : Q.C.rootSystem.root r ∈ compactRowCoordinateRoots (Fin ((datum).d % 2)) f :=
    he ▸ Set.mem_range_self r
  let _ : Nonempty (Idx) := hr.2.elim (fun k ↦ ⟨k.2.choose⟩) (fun k ↦ ⟨k.choose⟩)
  by_contra hn
  have hu := est hn hd
  have hs' : ¬ Separated (content₀) (v) := fun sep ↦ hno
    (ABPTV.orthogonal_action_separation X Q (ψ) f he (content₀) hv.nonneg
      hg F.cut I.irreducible hgood (C.outerStages I (ABPTV.theorem23 P)) sep)
  obtain ⟨J,hJ⟩ := hv.moving hz (h.orthogonal f he) hu hs'
  exact hn (proposition64 (e := e) (X := X) (h23 := ABPTV.theorem23 P) (R := retainedDatum hβ hdim ν)
    F.real F.rule hα hβ hdim hμ hlow H hH hJ (ho J hJ))

include F hε hδ hα hlow hμ hH hχ in
theorem at_selected
    (hg : ∀ i, (f i Q.grading).re = (content₀) i)
    (hs : RetainedSpectrum α β ε δ (datum) (v))
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (chains : ∀ i, 0 < (content₀) i → ∃ T : PositiveChain α β ε δ (v),
      T.Contains i ∧ T.Covered e X μ (ABPTV.theorem23 P))
    (ho : ∀ J, (datum).Admissible J → ∃ T : (datum).Column J,
      T.Realization e X μ (ABPTV.theorem23 P) α β ε δ)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  refine F.at_selected_of_estimates hε hδ hα hβ hdim ν hlow hμ H hH Λ hχ I hg hs hgood
    ?_ ho hno hout
  intro hn m hd
  exact positive_estimates_of_covered (e := e) (X := X) (h23 := ABPTV.theorem23 P)
    F.real F.rule hα hβ hμ hlow H hH hε hδ hd chains hn

end IntegralCartan
end ClassicalFPP.SectionSix
