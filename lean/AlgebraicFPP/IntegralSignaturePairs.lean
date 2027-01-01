import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagCompatibleRows
import AlgebraicFPP.IntegralFlagCartanCoordinates
import AlgebraicFPP.IntegralExchange

import AlgebraicFPP.IntegralPairedRows
import AlgebraicFPP.PrincipalCompactMetric
import AlgebraicFPP.CartanInclusionReal

/-! Paired rotations in the two possible orders of the signature rows. -/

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
local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "Frame" => RealFrame (CompactRowIndex (Fin ε) (Fin a))
  (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c


local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "E₀" => Basis.ofEquivFun (coords)
local notation "γ" => CoordinateConjugation.complexification A

include K hr in
theorem Actions.paired (T : SectionSeven.SpinTorus D (E₀))
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (f : Frame) (d : Actions P f) :
    PairedRows (γ).point (pointRepresentation d.large) (pointRepresentation d.small)
      R.extendedBasis R.initialBasis := by
  have hi (i) : (γ).tangent (P.compactTangentEquiv ((E₀) i).val) =
      - P.compactTangentEquiv ((E₀) i).val := by
    apply P.injective_inclusion
    rw [← ABPTV.InvariantDifferentials.inclusion_real P hr,map_neg,
      P.compactTangentEquiv_inclusion,SectionSeven.compact_rotation_value P hθ D hD]
    change (starRingEnd ℂ) Complex.I ⊗ₜ[ℝ] _ = - _
    rw [Complex.conj_I,TensorProduct.neg_tmul]
    rfl
  let a₀ : RowSigns a ε := ⟨fun _ ↦ false, by simp⟩
  let b₀ : RowSigns b δ := ⟨fun _ ↦ false, by simp⟩
  cases f with
  | first u v =>
    let p := a₀.placement.trans u.symm
    let q := b₀.placement.trans v.symm
    refine paired_rows_of_cartan T hε hδ p q (X := d.firstAction K)
      (Y := d.secondAction K) ?_ ?_ _ hi
    · refine realRow_of_placement (P := P) (D := D) (e := fun i ↦ (basis₀) (.inl i))
        a₀ _ (d.firstAction K) (d.top.move p) (fun t i ↦ (basis₀) (.inl i) t)
        (fun i t ↦ by simp [a₀,RowSigns.unit]) ?_
      intro t i j
      simp only [largeMatrix,signature_real_cartan_blocks P hθ D hD,
        Matrix.submatrix_apply,p,RealFrame.axis,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
        Equiv.trans_apply,Equiv.apply_symm_apply]
      rfl
    refine realRow_of_placement (P := P) (D := D) (e := fun i ↦ (basis₀) (.inr i))
      b₀ _ (d.secondAction K) (d.bot.move q) (fun t i ↦ (basis₀) (.inr i) t)
      (fun i t ↦ by simp [b₀,RowSigns.unit]) ?_
    intro t i j
    simp only [smallMatrix,signature_real_cartan_blocks P hθ D hD,
      Matrix.submatrix_apply,q,RealFrame.axis,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
      Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  | second u v =>
    let p := a₀.placement.trans v.symm
    let q := b₀.placement.trans u.symm
    apply PairedRows.swap
    refine paired_rows_of_cartan T hε hδ p q (X := d.secondAction K)
      (Y := d.firstAction K) ?_ ?_ _ hi
    · refine realRow_of_placement (P := P) (D := D) (e := fun i ↦ (basis₀) (.inl i))
        a₀ _ (d.secondAction K) (d.bot.move p) (fun t i ↦ (basis₀) (.inl i) t)
        (fun i t ↦ by simp [a₀,RowSigns.unit]) ?_
      intro t i j
      simp only [smallMatrix,signature_real_cartan_blocks P hθ D hD,
        Matrix.submatrix_apply,p,RealFrame.axis,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
        Equiv.trans_apply,Equiv.apply_symm_apply]
      rfl
    refine realRow_of_placement (P := P) (D := D) (e := fun i ↦ (basis₀) (.inr i))
      b₀ _ (d.firstAction K) (d.top.move q) (fun t i ↦ (basis₀) (.inr i) t)
      (fun i t ↦ by simp [b₀,RowSigns.unit]) ?_
    intro t i j
    simp only [largeMatrix,signature_real_cartan_blocks P hθ D hD,
      Matrix.submatrix_apply,q,RealFrame.axis,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
      Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl

#print axioms Actions.paired
end RowRotation
end ClassicalFPP.OrdinaryGrading
