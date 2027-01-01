import SharedGK.Modules.Basic
import AlgebraicFPP.CartanOperator
import AlgebraicFPP.IntegralInductionLaws

/-! The involutive form of the Hermitian criterion on the retained orthogonal factors. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSix
open SectionSeven

/-- The criterion stated with the involution, before normalization by Schur's lemma.
The real and compact data restrict its scope to the groups used here. -/
def InvolutiveCriterion : Prop :=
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
    Nonempty (SpinTorus D (Module.Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))) →
    ∀ (X : HC.{0} ρ.pair)
      (C : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))),
      Simple X → C.HasRealInfinitesimalCharacter X.obj.lieAction →
      (ABPTV.IsHermitian (P := P) ρ X ↔ ∃ T : X.obj.V →ₗ[ℂ] X.obj.V,
        ABPTV.IsCartanIntertwiner (P := P) X T ∧ Function.Involutive T)

def OrthogonalTwistCriterion : Prop :=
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
    Nonempty (SpinTorus D (Module.Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))) →
    ABPTV.HermitianCriterionStatement.{0,0,0} P

theorem InvolutiveCriterion.twist (h : InvolutiveCriterion) :
    OrthogonalTwistCriterion := by
  intro a b ε δ _ _ hε hδ A _ _ _ _ _ _ P ρ hθ D hD K _ hp hr hc ho hn ht X C hs hχ
  exact (ABPTV.cartanTwist_iff_involution (P := P) X hs).trans
    (h hε hδ P hθ D hD K hp hr hc ho hn ht X C hs hχ).symm

#print axioms InvolutiveCriterion.twist
end ClassicalFPP.SectionSix
