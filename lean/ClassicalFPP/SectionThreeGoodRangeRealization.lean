import ClassicalFPP.SectionThreeRealization
import ClassicalFPP.SectionThreeTypeARange
import ClassicalFPP.SectionThreeTerminalRange

noncomputable section

open LieAlgebra Module
open scoped TensorProduct BigOperators Classical

namespace ClassicalFPP.SectionThree

universe u w

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀}

/-- The good-range irreducibility input, stated for actual normalized
middle-degree cohomological induction. This is the external range theorem
used in the paper, not an axiom or a proof of that theorem. -/
def GoodRangeInductionIrreducibilityStatement (Q : ProperThetaStableParabolic P B) : Prop :=
  ∀ (Z : GKModule.{u} Q.leviPair) (param : Module.Dual ℂ Q.C.h),
    Z.IsHarishChandra → Z.IsIrreducible → Q.HasLeviInfinitesimalCharacter Z param →
      (∀ β, 0 < Q.shiftedPairing param β) →
        (Q.rightCohomologicalInduction Q.degree Z).IsIrreducible

/-- The datum selected by the lowest-type correspondence in Theorem 2.3.
Its conclusion needed here is only that the designated module is a
subquotient of the prescribed middle-degree induction. -/
structure SelectedCohomologicalDatum (Q : ProperThetaStableParabolic P B)
    (X : HarishChandraAction P V) where
  inducing : GKModule.{u} Q.leviPair
  parameter : Module.Dual ℂ Q.C.h
  harishChandra : inducing.IsHarishChandra
  irreducible : inducing.IsIrreducible
  character : Q.HasLeviInfinitesimalCharacter inducing parameter
  selected : GKModule.IsSubquotient X.toGKModule
    (Q.rightCohomologicalInduction Q.degree inducing)

/-- The standard root coordinates and the grading defining one unitary
factor in a classical Levi of type B, C, or D. -/
structure ClassicalSegmentCoordinates (Q : ProperThetaStableParabolic P B)
    (param : Module.Dual ℂ Q.C.h) (κ : Type w) [Fintype κ] where
  form : Q.C.rootSystem.InvariantForm
  basis : Basis κ ℂ (Module.Dual ℂ Q.C.h)
  scale : ℂ
  scale_ne : scale ≠ 0
  gram : ∀ i j, form.form (basis i) (basis j) = if i = j then scale else 0
  segment : Set κ
  grading : ∀ i, basis i Q.grading = if i ∈ segment then 1 else 0
  roots : ∀ β, IsClassicalCoordinateRoot basis (Q.C.rootSystem.root β)

/-- Standard type A coordinates, allowing their central linear relation
and the common central translation of the grading. -/
structure TypeASegmentCoordinates (Q : ProperThetaStableParabolic P B)
    (param : Module.Dual ℂ Q.C.h) (κ : Type w) [Fintype κ] where
  form : Q.C.rootSystem.InvariantForm
  coordinate : κ → Module.Dual ℂ Q.C.h
  scale : ℂ
  common : ℂ
  gradingShift : ℂ
  scale_ne : scale ≠ 0
  gram : ∀ i j, form.form (coordinate i) (coordinate j) =
    (if i = j then scale else 0) + common
  segment : Set κ
  grading : ∀ i, coordinate i Q.grading = (if i ∈ segment then 1 else 0) + gradingShift
  roots : ∀ β, ∃ i j, i ≠ j ∧ Q.C.rootSystem.root β = coordinate i - coordinate j
  weight : κ → ℂ
  parameter : param + Q.rhoU = ∑ i, weight i • coordinate i

namespace SelectedCohomologicalDatum

variable {Q : ProperThetaStableParabolic P B} {X : HarishChandraAction P V}
  (D : SelectedCohomologicalDatum Q X)

/-- The selected constituent is the entire induction in the good range. -/
theorem good_range_realization (hX : X.IsIrreducible)
    (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (hgood : ∀ β, 0 < Q.shiftedPairing D.parameter β) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization := by
  exact proper_good_range_realization_of_selected_subquotient Q D.inducing D.parameter
    D.harishChandra D.irreducible D.character hgood X hX
    (hIrred D.inducing D.parameter D.harishChandra D.irreducible D.character hgood) D.selected

/-- Lemma 3.4, including the actual induced realization in types B, C, D.
The selected datum and the external good-range irreducibility assertion
are precisely the representation-theoretic inputs used in its proof. -/
theorem separated_classical_realization {κ : Type w} [Fintype κ]
    (C : ClassicalSegmentCoordinates Q D.parameter κ)
    (hX : X.IsIrreducible) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (_hsegment : C.segment.Nonempty) {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    (hhigh : ∀ i ∈ C.segment, h ≤ (C.basis.repr (D.parameter + Q.rhoU) i).re)
    (hlow : ∀ j ∉ C.segment, |(C.basis.repr (D.parameter + Q.rhoU) j).re| ≤ ℓ) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization := by
  apply D.good_range_realization hX hIrred
  exact separated_classical_parabolic_good_range Q D.parameter C.form C.basis
    C.scale C.scale_ne C.gram C.segment C.grading C.roots hh hlh hhigh hlow

/-- Lemma 3.4 in type A, with the selected constituent identified with the
nonzero good-range induction. -/
theorem separated_typeA_realization {κ : Type w} [Fintype κ]
    (C : TypeASegmentCoordinates Q D.parameter κ)
    (hX : X.IsIrreducible) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (_hsegment : C.segment.Nonempty) {ℓ h : ℝ} (hlh : ℓ < h)
    (hhigh : ∀ i ∈ C.segment, h ≤ (C.weight i).re)
    (hlow : ∀ j ∉ C.segment, (C.weight j).re ≤ ℓ) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization := by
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
    (hX : X.IsIrreducible) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (a : Fin (r + 1) → ℝ) (ha : Antitone a) (hterminal : 1 < 2 * a (Fin.last r))
    {I : Type*} (size : I → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 1))
    (hcover : ∀ k, ∃ i j, coordinate i j = k)
    (hsigned : ∀ i j, s i j = (C.basis.repr (D.parameter + Q.rhoU) (coordinate i j)).re)
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (hstep : ∀ i (j : Fin (size i)), |s i j.succ - s i j.castSucc| ≤ 1) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization := by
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
    (hX : X.IsIrreducible) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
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
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization := by
  apply D.good_range_realization hX hIrred
  have hgrade (i) : C.basis i Q.grading = 1 := by simp only [C.grading, hfull, Set.mem_univ, ite_true]
  exact terminal_typeD_parabolic_good_range Q D.parameter C.form C.basis C.scale C.scale_ne
    (fun i j ↦ by split_ifs with hij <;> simpa [hij] using C.gram i j) hgrade C.roots
    a ha hnonzero hterminal size s coordinate hcoordinate hcover hsigned habs hmean hstep

end SelectedCohomologicalDatum
end ClassicalFPP.SectionThree
