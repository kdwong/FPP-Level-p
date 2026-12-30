import AlgebraicFPP.OuterInduction
import AlgebraicFPP.FineCharacter
import AlgebraicFPP.RelativeStages
import AlgebraicFPP.HCTheorem23

/-! The obstruction to a proper good-range coarsening for the selected parameter. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan
open ABPTV RationalComodule

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (X : HC.{0} (ambient P ha))

/-- Each proper coarsening contains a nilradical coroot on which the
selected shifted parameter fails strict positivity. The coarsening need
not have the same compact stabilizer as the original grading. -/
theorem nonpositive_coroot (hi : GoodRangeSimple (P := P) ha)
    (hno : ¬ HasProperWeaklyGood ha X) :
    letI := ambientPresentation P ha
    ∀ (I : ABPTV.BottomLayerInput C X) (H : Q.C.h),
    (∃ T : P.kReal, (H : ℂ ⊗[ℝ] g₀) = Complex.I ⊗ₜ[ℝ] (T : g₀)) →
    (∀ α : Q.C.h.root, (α.1 H).im = 0) →
    (∀ α : Q.C.h.root, 0 ≤ (α.1 Q.grading).re → 0 ≤ (α.1 H).re) →
    nonnegativeRootSubalgebra Q.C.h H ≠ ⊤ →
    ∃ α : Q.C.h.root, 0 < (α.1 H).re ∧
      (Q.C.rootSystem.coroot' α (C.fineParameter I (ABPTV.theorem23 P))).re ≤ 0 := by
  letI := ambientPresentation P ha
  intro I H hr hα hle hne
  have hs : Simple X := (ABPTV.simple_iff_irreducible (ambientPresentation P ha) X).mpr I.irreducible
  exact OuterStages.nonpositive_coroot ha X (outerStages_of_singularization ha Q _ (C.outerStages I (ABPTV.theorem23 P)))
    hs hi hno H hr hα hle hne

end ClassicalFPP.BottomLayerCartan
