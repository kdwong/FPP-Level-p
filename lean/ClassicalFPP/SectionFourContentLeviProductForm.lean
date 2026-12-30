import ClassicalFPP.SectionFourOriginalPairConjugation
import ClassicalFPP.SectionFourOriginalContentParabolic
import ClassicalFPP.SectionFourContentLeviUnitarity
import ClassicalFPP.SectionFourContentLeviProductLie
import ClassicalFPP.SectionFourReductiveProductHermitian

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

/-- The original real form on the graded Levi and its actual compact
stabilizer, obtained by restriction of the original ambient real form. -/
def originalGradedLeviPairConjugation (r : ℕ) (c : Fin r → ℝ) :
    PairConjugation (originalGradedLeviPair r c) :=
  (originalCompactLeviAmbientConjugation r c).restrictLie
    (originalGradedLevi r c).incl Subtype.val_injective
    (originalGradedLeviPair_inclusion r c) (originalGradedLeviPair_adjoint r c)
    (originalRotationLeviConjugation r c) (fun _ ↦ rfl)

@[simp] theorem originalGradedLeviPairConjugation_coordinate (r : ℕ) (c : Fin r → ℝ) :
    (originalGradedLeviPairConjugation r c).coordinate =
      CoordinateConjugation.complexification (compactLeviCoordinateAlgebra r c) := rfl

@[simp] theorem originalGradedLeviPairConjugation_lie (r : ℕ) (c : Fin r → ℝ) :
    (originalGradedLeviPairConjugation r c).lie = originalRotationLeviConjugation r c := rfl

theorem originalContentParabolic_point_conjugation
    (r : ℕ) (μ : Fin r → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (hP : (originalSymplecticCartanPair r).AdjointDefinedOverReal)
    (p : WithConv ((ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r (signedContent μ)) →ₐ[ℂ] ℂ)) :
    ((originalContentParabolic r μ hμ hc).leviPairConjugation hP).coordinate.point p =
      (originalGradedLeviPairConjugation r (signedContent μ)).coordinate.point p := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro x
  change conj (p.ofConv (((originalContentParabolic r μ hμ hc).leviPairConjugation hP).coordinate.equiv x)) =
    conj (p.ofConv ((CoordinateConjugation.complexification
      (compactLeviCoordinateAlgebra r (signedContent μ))).equiv x))
  exact congrArg (fun z ↦ conj (p.ofConv z))
    (originalContentParabolic_coordinate_conjugation r μ hμ hc hP x)

theorem exists_same_form_of_actions {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
    (X : Representations P) {γ δ : PairConjugation P} (H : X.InvariantHermitianForm γ)
    (hl : ∀ x, γ.lie x = δ.lie x)
    (hp : ∀ p, γ.coordinate.point p = δ.coordinate.point p) :
    ∃ K : X.InvariantHermitianForm δ, K.toForm = H.toForm := by
  refine ⟨⟨H.toForm,H.hermitian,?_,?_⟩,rfl⟩
  · intro x v w
    rw [← hl]
    exact H.lieInvariant x v w
  intro p v w
  rw [← hp]
  exact H.compactInvariant p v w

/-- The form supplied by Theorem 2.3 has the original graded Levi real
form. Its values on the underlying vector space are unchanged. -/
theorem exists_originalContentLeviForm
    (r : ℕ) (μ : Fin r → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (hP : (originalSymplecticCartanPair r).AdjointDefinedOverReal)
    (X : Representations (originalGradedLeviPair r (signedContent μ)))
    (H : X.InvariantHermitianForm ((originalContentParabolic r μ hμ hc).leviPairConjugation hP)) :
    ∃ K : X.InvariantHermitianForm (originalGradedLeviPairConjugation r (signedContent μ)),
      K.toForm = H.toForm := by
  exact exists_same_form_of_actions X H (fun _ ↦ Subtype.ext rfl)
    (originalContentParabolic_point_conjugation r μ hμ hc hP)

end ClassicalFPP.SectionFour
