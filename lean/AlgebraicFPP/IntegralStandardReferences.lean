import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralOrdinaryDescent
import AlgebraicFPP.IntegralAssociatedIntegrals
import AlgebraicFPP.IntegralInvolutiveCriterion

/-! The integral case of §§6.2–6.3. The only initial quotient is the one
at the given continuous parameter. The assertions on the moving family
are deduced from the ordinary intertwiners and compact multiplicities. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSix
open SectionSeven

open OrdinaryGrading.OrthogonalAxes.LineAxes

/-- Associated parabolics with the untwisted discrete coefficient of Lemma 6.3.
The positive standard image assertion is made on each simple tempered
inducing representation separately. -/
def IntegralStandardIntertwiners : Prop :=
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
    AssociatedIntegrals P hθ K D

theorem integral_analytic_laws (h : InvolutiveCriterion)
    (i : IntegralStandardIntertwiners) : IntegralAnalyticLaws := by
  intro a b ε δ _ _ hε hδ A _ _ _ _ _ _ P ρ hθ D hD K _ hp hr hc ho hn ht
  exact ⟨h.twist hε hδ P hθ D hD K hp hr hc ho hn ht,
    AssociatedIntegrals.operators P hθ K D (i hε hδ P hθ D hD K hp hr hc ho hn ht)⟩

/-- Integral projection on the group with trivial full rotation. The Cartan
labels, initial constituent, multiplicity, and fixed image along every
admissible deformation are those of the given representation. -/
theorem integral_projection_of_standard (q : IntegralOrdinaryCorrespondence)
    (h : InvolutiveCriterion) (i : IntegralStandardIntertwiners) :
    IntegralProjectionTheorem :=
  IntegralInductionTheorems.projection ⟨q, integral_analytic_laws h i⟩

#print axioms integral_analytic_laws
#print axioms integral_projection_of_standard
end ClassicalFPP.SectionSix
