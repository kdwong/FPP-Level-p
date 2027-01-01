import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralOrderedFrames
import AlgebraicFPP.IntegralFlagPositiveRows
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


/-- Assignment of the large and small rows, before the sign of the
large frame and the parity character of the line factors are chosen. -/
abbrev Placements (a b ε δ u s η ζ : ℕ) :=
  ∀ R : IntegralDatum, (VectorIndex u η ≃ Fin (R.c+R.d)) → PlaneOrder R s ζ →
    RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b))
      (R.c+R.d) R.c

inductive SignatureOrder :
    ∀ {u s η ζ : ℕ}, Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h) →
      Placements a b ε δ u s η ζ → Prop
  | direct : SignatureOrder (u := a) (s := b) (η := ε) (ζ := δ) (S.basis (basis₀))
      (fun _ p T ↦ .first (p.symm.trans S.top.placement) (T.numbers.symm.trans S.bottom.placement))
  | reversed : SignatureOrder (u := b) (s := a) (η := δ) (ζ := ε) (swapRows (S.basis (basis₀)))
      (fun _ p T ↦ .second (p.symm.trans S.bottom.placement) (T.numbers.symm.trans S.top.placement))

variable {u s η ζ : ℕ} {e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h)}
    {z : Placements a b ε δ u s η ζ}
    (ord : SignatureOrder P hθ D hD S e z)

include hr hc ρP ord in
theorem positioned_rows (p : VectorIndex u η ≃ Fin (R.c+R.d)) (T : PlaneOrder R s ζ) :
    Rows (R := R) P (z R p T) D e η ζ K := by
  cases ord with
  | direct => exact rows_first_at P hθ D hD K hr hc S p T
  | reversed => exact rows_second_at P hθ D hD K hr hc S p T

private theorem reversed_weights {H : Type} [AddCommGroup H] [Module ℂ H]
    (c : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H)) :
    (fun i ↦ swapRows c (.inl i)) = (fun i ↦ c (.inr i)) ∧
    (fun i ↦ swapRows c (.inr i)) = (fun i ↦ c (.inl i)) := by
  constructor <;> funext i <;> rw [swapRows,Basis.reindex_apply] <;> rfl

include ord in
theorem positioned_chamber
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD) :
    ∃ r : Reselection D, RowOrder r.t (fun i ↦ e (.inl i)) ∧
      RowOrder r.t (fun i ↦ e (.inr i)) := by
  obtain ⟨r,h₁,h₂⟩ := oriented_reselection P hθ D hD S hpos
  cases ord with
  | direct => exact ⟨r,h₁,h₂⟩
  | reversed =>
    exact ⟨r,(congrArg (RowOrder r.t) (reversed_weights (S.basis (basis₀))).1).mpr h₂,
      (congrArg (RowOrder r.t) (reversed_weights (S.basis (basis₀))).2).mpr h₁⟩

#print axioms positioned_rows
#print axioms positioned_chamber
end RowRotation
end ClassicalFPP.OrdinaryGrading
