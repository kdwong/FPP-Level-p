import ClassicalFPP.SectionFiveQuaternionicOrdinaryChamber
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRegularCoordinates

/-! Compatibility of the prescribed regular chamber with the original ordinary grading. -/

noncomputable section
open Langlands.RealCoveringGroups
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)

private def fineIntegral : A → ℤ :=
  Sum.elim (fun j ↦ -((j.val : ℤ) + 1))
    (Sum.elim (fun i ↦ (m : ℤ) + 2 * i.val + 1)
      (fun i ↦ (m : ℤ) + 2 * i.val + 2))

private def coarseIntegral : A → ℤ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ (i.val : ℤ) + 1) (fun i ↦ (i.val : ℤ) + 1))

private def signedIntegral (f : A → ℤ) : A ⊕ A → ℤ := Sum.elim f (fun i ↦ -f i)

private theorem fine_real (u : A ⊕ A) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicOrdinaryChamberCoordinates s m) u =
        (signedIntegral s m (fineIntegral s m) u : ℝ) := by
  rcases u with (i | (i | i)) | (i | (i | i)) <;>
    simp [OrdinaryInduction.splitDiagonalWeights, quaternionicOrdinaryChamberCoordinates,
      quaternionicOrdinaryChamberMagnitudes, signedIntegral, fineIntegral]

private theorem coarse_real (u : A ⊕ A) :
    quaternionicOrdinaryCanonicalSplitEigenvalues s m (quaternionicResidualRegularParameters s) u =
      (signedIntegral s m (coarseIntegral s m) u : ℝ) := by
  rcases u with (i | (i | i)) | (i | (i | i)) <;>
    simp [quaternionicOrdinaryCanonicalSplitEigenvalues, quaternionicOrdinaryCanonicalSplitWeights,
      OrdinaryInduction.splitDiagonalWeights, quaternionicResidualRegularParameters,
      signedIntegral, coarseIntegral]

private theorem integral_refinement (u v : A ⊕ A)
    (h : 0 < signedIntegral s m (fineIntegral s m) u -
      signedIntegral s m (fineIntegral s m) v) :
    0 ≤ signedIntegral s m (coarseIntegral s m) u -
      signedIntegral s m (coarseIntegral s m) v := by
  rcases u with (i | (i | i)) | (i | (i | i)) <;>
    rcases v with (j | (j | j)) | (j | (j | j))
  all_goals
    have hi := i.isLt
    have hj := j.isLt
    simp only [signedIntegral, fineIntegral, coarseIntegral, Sum.elim_inl, Sum.elim_inr] at h ⊢
    omega

/-- Every positive signed-coordinate difference of the prescribed
regular chamber has nonnegative weight for the original ordinary split
grading. Equal weights within a quaternionic line and the residual block
are retained, including in rank zero. -/
theorem quaternionicOrdinaryChamber_refines_split (u v : A ⊕ A)
    (h : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicOrdinaryChamberCoordinates s m) u -
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (quaternionicOrdinaryChamberCoordinates s m) v) :
    0 ≤ quaternionicOrdinaryCanonicalSplitEigenvalues s m (quaternionicResidualRegularParameters s) u -
      quaternionicOrdinaryCanonicalSplitEigenvalues s m (quaternionicResidualRegularParameters s) v := by
  rw [fine_real, fine_real] at h
  have hi : 0 < signedIntegral s m (fineIntegral s m) u -
      signedIntegral s m (fineIntegral s m) v := by exact_mod_cast h
  have hc := integral_refinement s m u v hi
  rw [coarse_real, coarse_real]
  exact_mod_cast hc

end ClassicalFPP.SectionFive
