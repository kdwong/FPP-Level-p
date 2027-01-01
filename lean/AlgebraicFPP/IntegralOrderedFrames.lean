import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagOrderedFrame
import AlgebraicFPP.IntegralFlagCartanCoordinates
import AlgebraicFPP.IntegralExchange

/-! The free choice of the large frame permits both determinant signs in even split signature. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
namespace RowRotation
open SectionSeven.Axes.RealFrame Langlands.LinearAlgebraicGroups

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρP : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}

open IntegralDatum
variable (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (K : ABPTV.CompactRealization A) (hr : P.AdjointDefinedOverReal)
  (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
  (S : PlaneSigns a b ε δ)
local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "Frame" => RealFrame (CompactRowIndex (Fin ε) (Fin a))
  (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c

include hr hc ρP

theorem rows_first_at (p : VectorIndex a ε ≃ Fin (R.c+R.d)) (T : PlaneOrder R b δ) :
    Rows (R := R) P (RealFrame.first (p.symm.trans S.top.placement) (T.numbers.symm.trans S.bottom.placement))
      D (S.basis (basis₀)) ε δ K := by
  let f : Frame := .first (p.symm.trans S.top.placement) (T.numbers.symm.trans S.bottom.placement)
  refine rows_of_placement P hθ f K hr hc (D := D) _ S p T
    (fun t i ↦ (basis₀) i t) (S.apply (basis₀)) ?_ ?_
  all_goals
    intro t i j
    simp only [largeMatrix, smallMatrix, signature_real_cartan_blocks P hθ D hD,
      Matrix.submatrix_apply, f, RealFrame.axis, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl

theorem rows_second_at (p : VectorIndex b δ ≃ Fin (R.c+R.d)) (T : PlaneOrder R a ε) :
    Rows (R := R) P (RealFrame.second (p.symm.trans S.bottom.placement) (T.numbers.symm.trans S.top.placement))
      D (swapRows (S.basis (basis₀))) δ ε K := by
  let f : Frame := .second (p.symm.trans S.bottom.placement) (T.numbers.symm.trans S.top.placement)
  refine rows_of_placement P hθ f K hr hc (D := D) _ ⟨S.bottom,S.top⟩ p T
    (fun t i ↦ (basis₀) (Equiv.sumComm _ _ i) t) ?_ ?_ ?_
  · intro i t
    rw [swapRows, Basis.reindex_apply, PlaneSigns.apply]
    cases i <;> rfl
  all_goals
    intro t i j
    simp only [largeMatrix, smallMatrix, signature_real_cartan_blocks P hθ D hD,
      Matrix.submatrix_apply, f, RealFrame.axis, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl

#print axioms rows_first_at
#print axioms rows_second_at
end RowRotation
end ClassicalFPP.OrdinaryGrading
