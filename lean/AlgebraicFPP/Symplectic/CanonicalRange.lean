import AlgebraicFPP.SelectedStage

/-! A separated block gives a proper realization in the algebraic category. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open SectionThree RationalComodule

universe w
variable {A₀ B g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  {X : HC.{0} (ambient P ha)}
  [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [T : Q.ambientPair.Presentation]

/-- Given the actual subquotient and separated coordinates, good-range
simplicity identifies the ambient simple module with the full induction.
The possibility of a zero induction is excluded by the subquotient. -/
theorem realization_of_separated_induction {ι : Type w} [Fintype ι]
    (Z : SelectedCohomologicalDatum (R := ambientPresentation P ha) Q X) :
    letI := ambientPresentation P ha
    ∀ (E : ClassicalSegmentCoordinates Q Z.parameter ι)
    (hX : (inCoordinates (P := P.pairCoordinates) (ambientPresentation P ha) X).IsIrreducible)
    (hi : GoodRangeSimple (P := P) ha) {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    (hhig : ∀ i ∈ E.segment, h ≤ (E.basis.repr (Z.parameter + Q.rhoU) i).re)
    (hlow : ∀ j ∉ E.segment, |(E.basis.repr (Z.parameter + Q.rhoU) j).re| ≤ ℓ),
    HasProperWeaklyGood ha X := by
  letI := ambientPresentation P ha
  intro E hX hi ℓ h hh hlh hhig hlow
  have hs : Simple X := (simple_iff_irreducible (ambientPresentation P ha) X).mpr hX
  obtain ⟨W,hw⟩ := exists_selectedStage ha Q T.linearReductivity Z
  apply SubquotientAt.realization ha X Q T.linearReductivity hs hi W
  rw [hw]
  exact separated_classical_parabolic_good_range Q Z.parameter E.form E.basis
    E.scale E.scale_ne E.gram E.segment E.grading E.roots hh hlh hhig hlow

end ClassicalFPP.ABPTV
