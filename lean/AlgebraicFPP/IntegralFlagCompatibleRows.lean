import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagCompactWeights
import AlgebraicFPP.IntegralFlagRowRotations
import AlgebraicFPP.IntegralFlagProjection
import AlgebraicFPP.OrthogonalPlaneSigns

/-! Compact axes compatible with the prescribed orientation of the two rows. -/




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
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)




open IntegralDatum
variable {u s ε₁ δ₁ : ℕ} {D : CompactWeightData P}

def Rows (D : CompactWeightData P) (e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h))
    (ε₁ δ₁ : ℕ) (K : ABPTV.CompactRealization A) : Prop :=
  ∀ d : Actions P f, Nonempty (LargeRowAxes e (d.firstAction K) (d.second K) ε₁) ∧
    Nonempty (SmallRowAxes e (d.first K) (d.secondAction K) δ₁)

variable (K : ABPTV.CompactRealization A) (hr : P.AdjointDefinedOverReal)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)

include hr hc hθ ρP in
theorem rows_of_placement (e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h))
    (S : PlaneSigns u s ε₁ δ₁) (p : VectorIndex u ε₁ ≃ Fin (R.c+R.d))
    (T : PlaneOrder R s δ₁) (w : D.h → Fin u ⊕ Fin s → ℂ)
    (hw : ∀ i t, e i t = S.units i • w t i)
    (hl : ∀ (t : D.h) i j,
        largeMatrix P f (P.compactTangentEquiv t.val) (p i) (p j) =
          realRowMatrix (Fin ε₁) (fun i ↦ w t (.inl i)) (S.top.placement i) (S.top.placement j))
    (hb : ∀ (t : D.h) i j,
        smallMatrix P f (P.compactTangentEquiv t.val) (T.numbers i) (T.numbers j) =
          realRowMatrix (Fin δ₁) (fun i ↦ w t (.inr i)) (S.bottom.placement i) (S.bottom.placement j)) :
    Rows P f D e ε₁ δ₁ K := by
  intro d
  constructor
  · have q := realRow_of_placement (P := P) (D := D) (e := fun i ↦ e (.inl i))
      S.top _ (d.firstAction K) (d.top.move p) (fun t i ↦ w t (.inl i))
      (fun i ↦ hw (.inl i)) hl
    exact ⟨largeOfReal (t := e) q (d.large_rotations hθ K hr p)
      (d.large_form hθ K hc).some⟩
  have q := realRow_of_placement (P := P) (D := D) (e := fun i ↦ e (.inr i))
    S.bottom T.row (d.secondAction K) (d.bot.move T.numbers) (fun t i ↦ w t (.inr i))
    (fun i ↦ hw (.inr i)) hb
  exact ⟨smallOfReal (t := e) T q (d.small_rotations hθ K hr)⟩

#print axioms rows_of_placement
end RowRotation
end ClassicalFPP.OrdinaryGrading
