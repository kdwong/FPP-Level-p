import ClassicalFPP.SectionFourCoarseContentParabolic
import ClassicalFPP.SectionFourContentLeviProductForm
import ClassicalFPP.SectionFourLemma42Theorem

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

theorem originalAdaptedParabolic_point_conjugation
    (r : ℕ) (μ : Fin r → ℤ) (hμ : Antitone μ) (c : Fin r → ℝ) (hc : c ≠ 0)
    (ha : ∀ α : (originalNativeFullCartan r).root,
      (originalLowestPositiveCartan r μ hμ).rootBase.IsPos α →
        0 ≤ (α.1 (originalNativeFullCartanParameter r c)).re)
    (hP : (originalSymplecticCartanPair r).AdjointDefinedOverReal)
    (p : WithConv ((ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c) →ₐ[ℂ] ℂ)) :
    ((originalAdaptedGradingParabolic r μ hμ c hc ha).leviPairConjugation hP).coordinate.point p =
      (originalGradedLeviPairConjugation r c).coordinate.point p := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro x
  change conj (p.ofConv (((originalAdaptedGradingParabolic r μ hμ c hc ha).leviPairConjugation hP).coordinate.equiv x)) =
    conj (p.ofConv ((CoordinateConjugation.complexification
      (compactLeviCoordinateAlgebra r c)).equiv x))
  exact congrArg (fun z ↦ conj (p.ofConv z))
    ((by
      obtain ⟨y, rfl⟩ := compactLeviComplexRestriction_surjective r c x
      have hcoordinate :
          ((originalAdaptedGradingParabolic r μ hμ c hc ha).compactLeviCoordinateConjugation hP).equiv
            ((originalAdaptedGradingParabolic r μ hμ c hc ha).restriction y) =
          (CoordinateConjugation.complexification (compactLeviCoordinateAlgebra r c)).equiv
            ((originalAdaptedGradingParabolic r μ hμ c hc ha).restriction y) := by
        rw [(originalAdaptedGradingParabolic r μ hμ c hc ha).compactLeviCoordinateConjugation_apply hP]
        exact compactLeviComplexRestriction_conjugation r c y
      exact hcoordinate))

/-- The form supplied by Theorem 2.3 has the original graded Levi real
form. Its values on the underlying vector space are unchanged. -/
theorem exists_originalAdaptedLeviForm
    (r : ℕ) (μ : Fin r → ℤ) (hμ : Antitone μ) (c : Fin r → ℝ) (hc : c ≠ 0)
    (ha : ∀ α : (originalNativeFullCartan r).root,
      (originalLowestPositiveCartan r μ hμ).rootBase.IsPos α →
        0 ≤ (α.1 (originalNativeFullCartanParameter r c)).re)
    (hP : (originalSymplecticCartanPair r).AdjointDefinedOverReal)
    (X : Representations (originalGradedLeviPair r c))
    (H : X.InvariantHermitianForm ((originalAdaptedGradingParabolic r μ hμ c hc ha).leviPairConjugation hP)) :
    ∃ K : X.InvariantHermitianForm (originalGradedLeviPairConjugation r c),
      K.toForm = H.toForm := by
  refine ⟨{ toForm := H.toForm
            hermitian := H.hermitian
            lieInvariant := H.lieInvariant
            compactInvariant := ?_ }, rfl⟩
  intro p v w
  rw [← originalAdaptedParabolic_point_conjugation r μ hμ c hc ha hP p]
  exact H.compactInvariant p v w

/-- The actual irreducible module for any adapted original Levi admits
the proved Hermitian tensor factorization, with its original form fixed. -/
theorem originalAdaptedLevi_factors_exist
    {r p q : ℕ} (μ : Fin r → ℤ) (hμ : Antitone μ) (c : Fin r → ℝ) (hc : c ≠ 0)
    (ha : ∀ α : (originalNativeFullCartan r).root,
      (originalLowestPositiveCartan r μ hμ).rootBase.IsPos α →
        0 ≤ (α.1 (originalNativeFullCartanParameter r c)).re)
    (e : Fin r ≃ Fin p ⊕ Fin q)
    (hsep : ∀ i j, c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))
    (habs : ∀ i j, |c (e.symm (.inl i))| ≠ |c (e.symm (.inr j))|)
    (hP : (originalSymplecticCartanPair r).AdjointDefinedOverReal)
    (M : Representations.{0} (originalGradedLeviPair r c)) (hM : M.IsIrreducible)
    (hfin : HasFiniteMultiplicities M.coaction)
    (b : M.InvariantHermitianForm
      ((originalAdaptedGradingParabolic r μ hμ c hc ha).leviPairConjugation hP))
    (hb : b.toForm.Nondegenerate) :
    Nonempty (LeviTensorFactors c e hsep
      ((originalAdaptedGradingParabolic r μ hμ c hc ha).leviPairConjugation hP) M) := by
  obtain ⟨K, hK⟩ := exists_originalAdaptedLeviForm r μ hμ c hc ha hP M b
  exact LeviTensorFactors.nonempty_of_form c e hsep
    ((originalAdaptedGradingParabolic r μ hμ c hc ha).leviPairConjugation hP) M
    habs hM hfin b hb K hK

end ClassicalFPP.SectionFour
