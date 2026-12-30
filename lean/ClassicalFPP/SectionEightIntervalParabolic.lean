import ClassicalFPP.SectionEightIntervalGrading
import ClassicalFPP.NegativeGradingRoot
import ClassicalFPP.GradingParabolic

/-! The proper theta-stable parabolic of a retained interval. The
compact Levi is the algebraic stabilizer of the contracted diagonal. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2800
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open ClassicalFPP.SectionSix

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n d : ℕ} {t : ℤ} {C : StarCoordinates D n} {S : Sites (Fin n)}
  (T : DiagonalChamber C S.shifted)

theorem grading_negative (L : Longest S d t) (hd : d < n) :
    ∃ α : T.cartan.h.root, (α.val (T.element (S.grading d))).re < 0 := by
  obtain ⟨i,hi⟩ := L.grading_ne_zero hd
  apply exists_negative_root_of_grading (H := T.element (S.grading d))
    T.cartan.rootSystem (T.real_root _) (T.weights (.inl i))
  rw [T.weights_element]
  exact_mod_cast hi

/-- The grading is nonzero precisely when a site remains outside the
interval. In that case the parabolic is proper, even if the retained
interval is empty or consists of a single zero. -/
def parabolic (hD : D.HasKillingNorm) (L : Longest S d t) (hd : d < n) :
    ProperThetaStableParabolic P
      (compactGradingStabilizer P (T.element (S.grading d)).val) :=
  properThetaStableParabolicOfGrading P T.cartan (T.element (S.grading d))
    (T.imaginary hD _) (C.diagonalElement (S.grading d)).val.property
    (T.real_root _) (T.grading_adapted d) (T.grading_negative L hd) T.stable

end ClassicalFPP.SectionEight.DiagonalChamber
