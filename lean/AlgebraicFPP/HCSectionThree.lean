import AlgebraicFPP.HCRealization
import AlgebraicFPP.HCSelected

/-! Proper realizations in the classical, unitary, and terminal cases of Section 3. -/
noncomputable section

open CategoryTheory LieAlgebra Module Langlands.HarishChandra
open scoped TensorProduct BigOperators Classical

namespace ClassicalFPP.ABPTV
open ClassicalFPP.SectionThree

universe u w

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

namespace SelectedCohomologicalDatum

variable {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {X : HC.{u} R.pair}
  (D : ABPTV.SelectedCohomologicalDatum Q X)

/-- The selected constituent is the entire induction in the good range. -/
theorem good_range_realization (hX : (inCoordinates R X).IsIrreducible)
    (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (hgood : ∀ β, 0 < Q.shiftedPairing D.parameter β) :
    HasProperGoodRangeRealization R X ∧ HasProperWeaklyGoodRangeRealization R X := by
  have hI := hIrred D.inducing D.parameter D.harishChandra D.irreducible D.character hgood
  obtain ⟨e⟩ := SectionThree.nonempty_iso_of_irreducible_subquotient
    hX hI D.selected
  let Z : HC.{u} Q.leviPresentation.pair :=
    ⟨D.inducing,D.inducing.isHC_iff.mpr D.harishChandra⟩
  have hZ : Simple Z := (HC.simple_iff Z).mpr ((GK.simple_iff D.inducing).mpr
    ((Representations.simple_iff (P := Q.leviPair) D.inducing).mp D.irreducible))
  have h : HasProperGoodRangeRealization R X :=
    ⟨B,inferInstance,inferInstance,Q,inferInstance,Z,D.parameter,hZ,D.character,hgood,⟨e⟩⟩
  exact ⟨h,h.weaklyGood⟩

/-- Lemma 3.4, including the actual induced realization in types B, C, D.
The selected datum and the external good-range irreducibility assertion
are precisely the representation-theoretic inputs used in its proof. -/
theorem separated_classical_realization {κ : Type w} [Fintype κ]
    (C : ClassicalSegmentCoordinates Q D.parameter κ)
    (hX : (inCoordinates R X).IsIrreducible) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (_hsegment : C.segment.Nonempty) {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    (hhigh : ∀ i ∈ C.segment, h ≤ (C.basis.repr (D.parameter + Q.rhoU) i).re)
    (hlow : ∀ j ∉ C.segment, |(C.basis.repr (D.parameter + Q.rhoU) j).re| ≤ ℓ) :
    HasProperGoodRangeRealization R X ∧ HasProperWeaklyGoodRangeRealization R X := by
  apply D.good_range_realization hX hIrred
  exact separated_classical_parabolic_good_range Q D.parameter C.form C.basis
    C.scale C.scale_ne C.gram C.segment C.grading C.roots hh hlh hhigh hlow

/-- Lemma 3.4 in type A, with the selected constituent identified with the
nonzero good-range induction. -/
theorem separated_typeA_realization {κ : Type w} [Fintype κ]
    (C : TypeASegmentCoordinates Q D.parameter κ)
    (hX : (inCoordinates R X).IsIrreducible) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (_hsegment : C.segment.Nonempty) {ℓ h : ℝ} (hlh : ℓ < h)
    (hhigh : ∀ i ∈ C.segment, h ≤ (C.weight i).re)
    (hlow : ∀ j ∉ C.segment, (C.weight j).re ≤ ℓ) :
    HasProperGoodRangeRealization R X ∧ HasProperWeaklyGoodRangeRealization R X := by
  apply D.good_range_realization hX hIrred
  exact separated_typeA_parabolic_good_range Q D.parameter C.form C.coordinate
    C.scale C.common C.gradingShift C.scale_ne C.gram C.segment C.grading C.roots
    C.weight C.parameter hlh hhigh hlow

/-- Lemma 3.5 in type B. Unit steps are required within each fundamental
chain, and every chain has positive mean. The conclusion concerns the
designated module, not merely its infinitesimal-character inequalities. -/
theorem terminal_typeB_realization {r : ℕ}
    (C : ClassicalSegmentCoordinates Q D.parameter (Fin (r + 1)))
    (hfull : C.segment = Set.univ)
    (hX : (inCoordinates R X).IsIrreducible) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (a : Fin (r + 1) → ℝ) (ha : Antitone a) (hterminal : 1 < 2 * a (Fin.last r))
    {I : Type*} (size : I → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 1))
    (hcover : ∀ k, ∃ i j, coordinate i j = k)
    (hsigned : ∀ i j, s i j = (C.basis.repr (D.parameter + Q.rhoU) (coordinate i j)).re)
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (hstep : ∀ i (j : Fin (size i)), |s i j.succ - s i j.castSucc| ≤ 1) :
    HasProperGoodRangeRealization R X ∧ HasProperWeaklyGoodRangeRealization R X := by
  apply D.good_range_realization hX hIrred
  have hgrade (i) : C.basis i Q.grading = 1 := by simp only [C.grading, hfull, Set.mem_univ, ite_true]
  exact terminal_typeB_parabolic_good_range Q D.parameter C.form C.basis C.scale C.scale_ne
    (fun i j ↦ by split_ifs with hij <;> simpa [hij] using C.gram i j) hgrade C.roots
    a ha hterminal size s coordinate hcover hsigned habs hmean hstep

/-- Lemma 3.5 in type D, using the two smallest absolute coordinates and
the selected subquotient of actual middle-degree induction. -/
theorem terminal_typeD_realization {r : ℕ}
    (C : ClassicalSegmentCoordinates Q D.parameter (Fin (r + 2)))
    (hfull : C.segment = Set.univ)
    (hX : (inCoordinates R X).IsIrreducible) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (a : Fin (r + 2) → ℝ) (ha : Antitone a) (hnonzero : ∀ k, 0 < a k)
    (hterminal : 1 < a (Fin.last r).castSucc + a (Fin.last (r + 1)))
    {I : Type*} (size : I → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 2))
    (hcoordinate : ∀ i, Function.Injective (coordinate i))
    (hcover : ∀ k, ∃ i j, coordinate i j = k)
    (hsigned : ∀ i j, s i j = (C.basis.repr (D.parameter + Q.rhoU) (coordinate i j)).re)
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (hstep : ∀ i (j : Fin (size i)), |s i j.succ - s i j.castSucc| ≤ 1) :
    HasProperGoodRangeRealization R X ∧ HasProperWeaklyGoodRangeRealization R X := by
  apply D.good_range_realization hX hIrred
  have hgrade (i) : C.basis i Q.grading = 1 := by simp only [C.grading, hfull, Set.mem_univ, ite_true]
  exact terminal_typeD_parabolic_good_range Q D.parameter C.form C.basis C.scale C.scale_ne
    (fun i j ↦ by split_ifs with hij <;> simpa [hij] using C.gram i j) hgrade C.roots
    a ha hnonzero hterminal size s coordinate hcoordinate hcover hsigned habs hmean hstep

end SelectedCohomologicalDatum
end ClassicalFPP.ABPTV
