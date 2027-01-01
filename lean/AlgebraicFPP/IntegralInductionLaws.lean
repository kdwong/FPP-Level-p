import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralSourceAtProjection
import AlgebraicFPP.IntegralSeriesFromParameter
import AlgebraicFPP.IntegralFlagSwap

/-! Descending to the nontrivial orthogonal factor of the indicated size. -/

set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 780000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open IntegralDatum SectionSeven OrdinaryGrading OrthogonalAxes LineAxes RowRotation
attribute [local instance 100] LieRing.ofAssociativeRing


def IntegralAnalyticLaws : Prop :=
  ∀ {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)],
  ε ≤ 1 → δ ≤ 1 →
  ∀ {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    [ρ : P.pairCoordinates.Presentation]
    (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    (D : CompactWeightData P)
    (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
    (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K],
    HasSignatureAction P → P.AdjointDefinedOverReal →
    (∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1) →
    D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD →
    D.HasKillingNorm →
    Nonempty (SpinTorus D (Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))) →
    ABPTV.HermitianCriterionStatement.{0,0,0} P ∧ IntegralOperators P hθ K D

structure IntegralInductionTheorems : Prop where
  ordinary : IntegralOrdinaryCorrespondence
  standard : IntegralAnalyticLaws

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
    {R : IntegralDatum} {I : Finset (Fin R.f)}

theorem Admissible.dimensions (h : R.Admissible I)
    (shape : R.HasShape β a ε δ) : 0 < R.f ∧ 2 < (ε + (a+a)) + (δ + (b+b)) := by
  have hl := shape.large
  have hs := shape.small
  have hd := h.large_enough
  obtain ⟨i,_⟩ := h.nonempty
  have := i.isLt
  omega

theorem IntegralDatum.integral_size (h : R.Admissible I)
    (shape : R.HasShape β a ε δ) : 0 < R.f ∧
    2 < Fintype.card (OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)) ∧
    2 < Fintype.card (OrthogonalCompactIndex (Fin δ) (Fin b) (Fin ε) (Fin a)) := by
  have := Admissible.dimensions h shape
  simp only [OrthogonalCompactIndex,CompactRowIndex,Fintype.card_sum,Fintype.card_fin]
  omega

section Exchange
variable {g h A B : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing h] [LieAlgebra ℝ h]
  [FiniteDimensional ℝ h] [IsSemisimple ℝ h] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g} {Q : CartanPair B h} {D : CompactWeightData P} {E : CompactWeightData Q}
  {s t : ℕ}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {f : Basis (Fin s ⊕ Fin t) ℂ (Dual ℂ E.h)}
  {hs : s ≤ a} {ht : t ≤ b} {p : D.h →ₗ[ℂ] E.h}

theorem TailCartan.exchange (h : TailCartan e f hs ht p) :
    TailCartan (swapRows e) (swapRows f) ht hs p := by
  constructor
  · intro i H
    rw [swapRows, swapRows, Basis.reindex_apply, Basis.reindex_apply]
    exact h.2 i H
  intro i H
  rw [swapRows, swapRows, Basis.reindex_apply, Basis.reindex_apply]
  exact h.1 i H

end Exchange

#print axioms IntegralDatum.integral_size
#print axioms TailCartan.exchange
end ClassicalFPP.SectionSix
