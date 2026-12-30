import ClassicalFPP.SectionEightUnitaryGrading
import ClassicalFPP.SectionEightIntervalDominance
import AlgebraicFPP.DominantGrading
import AlgebraicFPP.GradedCartan

/-! The parabolic of the positive chains, with its compact grading
and the inclusion of the parabolic of the projected parameter. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 3800
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open SectionSix

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {n d : ℕ} [Nontrivial (Fin n)] {t : ℤ}
  {C : StarCoordinates D n} {S : Sites (Fin n)}
  (T : DiagonalChamber C S.shifted) (hD : D.HasKillingNorm)
  (L : Longest S d t) (hd : d < n) [(T.parabolic hD L hd).ambientPair.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hP : P.AdjointDefinedOverReal)

local notation "Uᵢ" => T.bottom hD L hd hK hP

theorem unitary_weight :
    ∃ (b : (Uᵢ).Weight) (hb : (Uᵢ).Dominant (fun _ ↦ True) b) (hn : b ≠ 0),
      let V := (Uᵢ).atWeight b hb hn
      V.ContainsLambdaAParabolic (realCoordinateWeightMap C.basis S.signedContent) ∧
      V.compactGrading = C.diagonalElement S.unitaryGrade := by
  obtain ⟨b,hb,hn,he⟩ := (Uᵢ).dominant_grading (T.element S.unitaryGrade)
    (T.imaginary hD _) (T.real_root _) T.unitary_adapted (T.unitary_proper L hd)
  refine ⟨b,hb,hn, (Uᵢ).atWeight_contains_of_sign _ b hb hn ?_,?_⟩
  · intro α hα
    have hu : 0 ≤ (α.val (T.element S.unitaryGrade)).re := T.unitary_nonnegative α
      ((C.pairing_nonneg_iff (Uᵢ) S.signedContent α).mp hα)
    rw [← he,(Uᵢ).projectedParameterCompactGrading_root,Complex.ofReal_re] at hu
    exact hu
  apply T.embed.injective
  exact he

end ClassicalFPP.SectionEight.DiagonalChamber
