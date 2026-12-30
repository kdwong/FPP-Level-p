import AlgebraicFPP.HCTheorem23
import AlgebraicFPP.HCBottomLayerApplications
import AlgebraicFPP.HCTerminalTransfer
import AlgebraicFPP.HCSectionThree
open Langlands.HarishChandra

noncomputable section

open LieAlgebra Module
open scoped TensorProduct BigOperators Classical

namespace ClassicalFPP

universe u w

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

namespace SectionThree

variable {C : BottomLayerCartan D Q} {X : HC.{u} R.pair}
  (I : ABPTV.BottomLayerInput C X)

/-- The selected good-range realization obtained from Theorem 2.3. -/
theorem good_range_realization_of_theorem23
    (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (hgood : ∀ β, 0 < Q.shiftedPairing (I.selectedLevi (ABPTV.theorem23 P)).parameter β) :
    ABPTV.HasProperGoodRangeRealization (P := P) R X ∧
      ABPTV.HasProperWeaklyGoodRangeRealization (P := P) R X :=
  (I.selectedLevi (ABPTV.theorem23 P)).toSelectedCohomologicalDatum.good_range_realization I.irreducible hIrred hgood

/-- Lemma 3.4 in types B, C and D, using the Levi selected by Theorem 2.3. -/
theorem separated_classical_realization_of_theorem23 {κ : Type w} [Fintype κ]
    (S : ClassicalSegmentCoordinates Q (I.selectedLevi (ABPTV.theorem23 P)).parameter κ)
    (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (hsegment : S.segment.Nonempty) {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    (hhigh : ∀ i ∈ S.segment, h ≤ (S.basis.repr ((I.selectedLevi (ABPTV.theorem23 P)).parameter + Q.rhoU) i).re)
    (hlow : ∀ j ∉ S.segment, |(S.basis.repr ((I.selectedLevi (ABPTV.theorem23 P)).parameter + Q.rhoU) j).re| ≤ ℓ) :
    ABPTV.HasProperGoodRangeRealization (P := P) R X ∧
      ABPTV.HasProperWeaklyGoodRangeRealization (P := P) R X :=
  (I.selectedLevi (ABPTV.theorem23 P)).toSelectedCohomologicalDatum.separated_classical_realization S I.irreducible hIrred
    hsegment hh hlh hhigh hlow

/-- Lemma 3.4 in type A, using the Levi selected by Theorem 2.3. -/
theorem separated_typeA_realization_of_theorem23 {κ : Type w} [Fintype κ]
    (S : TypeASegmentCoordinates Q (I.selectedLevi (ABPTV.theorem23 P)).parameter κ)
    (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (hsegment : S.segment.Nonempty) {ℓ h : ℝ} (hlh : ℓ < h)
    (hhigh : ∀ i ∈ S.segment, h ≤ (S.weight i).re)
    (hlow : ∀ j ∉ S.segment, (S.weight j).re ≤ ℓ) :
    ABPTV.HasProperGoodRangeRealization (P := P) R X ∧
      ABPTV.HasProperWeaklyGoodRangeRealization (P := P) R X :=
  (I.selectedLevi (ABPTV.theorem23 P)).toSelectedCohomologicalDatum.separated_typeA_realization S I.irreducible hIrred
    hsegment hlh hhigh hlow

/-- The type B realization in Lemma 3.5 from Theorem 2.3 and the
signed steps supplied by the unitary transfer. -/
theorem terminal_typeB_realization_of_theorem23 {r : ℕ}
    (S : ClassicalSegmentCoordinates Q (I.selectedLevi (ABPTV.theorem23 P)).parameter (Fin (r + 1)))
    (hfull : S.segment = Set.univ) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (HX : ABPTV.InvariantHermitianForm (P := P) R X) (hHX : HX.Nondegenerate)
    (b : (I.selectedLevi (ABPTV.theorem23 P)).LeviForm) (hb : b.toForm.Nondegenerate)
    (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (a : Fin (r + 1) → ℝ) (ha : Antitone a) (hterminal : 1 < 2 * a (Fin.last r))
    {ι : Type*} (size : ι → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 1))
    (hcover : ∀ k, ∃ i j, coordinate i j = k)
    (hsigned : ∀ i j, s i j = (S.basis.repr ((I.selectedLevi (ABPTV.theorem23 P)).parameter + Q.rhoU) (coordinate i j)).re)
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (chain : ∀ i, ABPTV.SectionThree.TerminalUnitaryChain I (ABPTV.theorem23 P) b (s i)) :
    ABPTV.HasProperGoodRangeRealization (P := P) R X ∧
      ABPTV.HasProperWeaklyGoodRangeRealization (P := P) R X :=
  (I.selectedLevi (ABPTV.theorem23 P)).toSelectedCohomologicalDatum.terminal_typeB_realization S hfull I.irreducible hIrred
    a ha hterminal size s coordinate hcover hsigned habs hmean
    (fun i ↦ (chain i).steps_le_one I (ABPTV.theorem23 P) HX hHX hb hXpos)

/-- The type D realization in Lemma 3.5 from Theorem 2.3 and the
signed steps supplied by the unitary transfer. -/
theorem terminal_typeD_realization_of_theorem23 {r : ℕ}
    (S : ClassicalSegmentCoordinates Q (I.selectedLevi (ABPTV.theorem23 P)).parameter (Fin (r + 2)))
    (hfull : S.segment = Set.univ) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (HX : ABPTV.InvariantHermitianForm (P := P) R X) (hHX : HX.Nondegenerate)
    (b : (I.selectedLevi (ABPTV.theorem23 P)).LeviForm) (hb : b.toForm.Nondegenerate)
    (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (a : Fin (r + 2) → ℝ) (ha : Antitone a) (hnonzero : ∀ k, 0 < a k)
    (hterminal : 1 < a (Fin.last r).castSucc + a (Fin.last (r + 1)))
    {ι : Type*} (size : ι → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 2))
    (hcoordinate : ∀ i, Function.Injective (coordinate i))
    (hcover : ∀ k, ∃ i j, coordinate i j = k)
    (hsigned : ∀ i j, s i j = (S.basis.repr ((I.selectedLevi (ABPTV.theorem23 P)).parameter + Q.rhoU) (coordinate i j)).re)
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (chain : ∀ i, ABPTV.SectionThree.TerminalUnitaryChain I (ABPTV.theorem23 P) b (s i)) :
    ABPTV.HasProperGoodRangeRealization (P := P) R X ∧
      ABPTV.HasProperWeaklyGoodRangeRealization (P := P) R X :=
  (I.selectedLevi (ABPTV.theorem23 P)).toSelectedCohomologicalDatum.terminal_typeD_realization S hfull I.irreducible hIrred
    a ha hnonzero hterminal size s coordinate hcoordinate hcover hsigned habs hmean
    (fun i ↦ (chain i).steps_le_one I (ABPTV.theorem23 P) HX hHX hb hXpos)

end SectionThree
end ClassicalFPP
