import ClassicalFPP.SectionEightRadicalShift
import ClassicalFPP.SectionEightIntervalSpectrum
import ClassicalFPP.SectionSixSignedWeightCoordinates

/-! Folding the infinitesimal character at the contracted and uncontracted sites. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix

variable {n d : ℕ} {S : Sites (Fin n)}

theorem Sites.contract_sign (S : Sites (Fin n)) (d : ℕ) (i : Fin n) (x : ℝ) :
    let y := if contract d (S.signedContent i) < 0 then -x else x
    |y| = |S.orientation i * x| ∧
      (0 < Longest.height S d i → y = S.orientation i * x) := by
  dsimp only
  constructor
  · rw [abs_mul]
    rcases S.orientation_sign i with h|h <;> rw [h] <;> split <;> simp
  intro hi
  have hn := abs_pos.mp hi
  change contract d (S.signedContent i) ≠ 0 at hn
  have he : contract d (S.signedContent i) = S.signedContent i := by
    unfold contract at hn ⊢
    split_ifs at hn ⊢ <;> first | contradiction | rfl
  rw [he] at hn ⊢
  unfold signedContent at hn ⊢
  rcases S.orientation_sign i with h|h
  · rw [h, one_mul] at hn
    have hp := lt_of_le_of_ne (S.nonnegative i) hn.symm
    rw [h,one_mul,one_mul,if_neg hp.not_gt]
  rw [h,neg_one_mul] at hn
  have hp : 0 < S.content i := lt_of_le_of_ne (S.nonnegative i)
    (fun hz ↦ hn (by rw [← hz,neg_zero]))
  rw [h,neg_one_mul,neg_one_mul,if_pos (neg_neg_of_pos hp)]

namespace StarCoordinates
variable {A g B : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  (C : StarCoordinates D n) (U : BottomLayerCartan D Q)

/-- The sign on a noncontracted site is determined by the original
row. On the retained sites only the absolute values are compared. -/
theorem folded_parameter (ψ : Module.Dual ℂ Q.C.h)
    (hg : U.compactGrading = C.diagonalElement (S.grading d)) (i : Fin n) :
    let y := ((C.foldedBasis U).repr ψ i).re
    let x := ((C.basis.repr (ψ.comp U.includeCompact)) i).re
    |y| = |S.orientation i * x| ∧ (0 < Longest.height S d i → y = S.orientation i * x) := by
  have hh : height Q (C.fullBasis U i) = contract d (S.signedContent i) := by
    change ((C.fullBasis U i) Q.grading).re = _
    rw [← U.grading_eq,C.fullBasis_include,hg,← C.basis_apply,C.diagonalElement_apply,
      Complex.ofReal_re]
    <;> rfl
  dsimp only
  rw [foldedBasis,nonnegativeHeightBasis_coefficients,hh,C.repr_restrict]
  rw [apply_ite Complex.re,Complex.neg_re]
  exact S.contract_sign d i _

end StarCoordinates
end ClassicalFPP.SectionEight
