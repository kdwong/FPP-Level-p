import ClassicalFPP.ComoduleHomCongr
import ClassicalFPP.OrdinaryCompactFixedFibre
import ClassicalFPP.OrdinaryInductionAffineAction

noncomputable section

open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : Representations.{u} L)

/-- Compact reciprocity and an affine inducing differential give an
evaluation-preserving compact realization with affine infinitesimal action. -/
theorem exists_parameterCompactAffineFamily
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {K : Type*} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (χ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (hcompact : ∀ t : ℂ, ((χ t).value : B) = 1)
    (hF : ∀ (t : ℂ) (U : Type u) [AddCommGroup U] [Module ℂ U]
      (c : TauCeti.Comodule ℂ A U),
      Function.Bijective (N.parameterEvaluationCompactHom hP (χ t) Z c))
    (ζ : Module.Dual ℂ g)
    (hζ : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ζ (P.inclusion D) = 0)
    (hχ : ∀ (t : ℂ) (Y : N.parabolicData.parabolic),
      (χ t).differential Y - (χ 0).differential Y = t * ζ Y.val) :
    let X (t : ℂ) := (N.parameterFunctor (χ t) hP).obj Z
    let ev (t : ℂ) := N.parameterEvaluation hP (χ t) Z
    ∃ E : ∀ t : ℂ, (X 0).V ≃ₗ[ℂ] (X t).V,
      (∀ t, (E t).toLinearMap.rTensor A ∘ₗ (X 0).coact =
        (X t).coact ∘ₗ (E t).toLinearMap) ∧
      (∀ t x, ev t (E t x) = ev 0 x) ∧
      let π := N.parameterTransportedAction hP Z χ E
      (∀ t Y x, π t Y x = π 0 Y x + t • (π 1 Y x - π 0 Y x)) ∧
      ∀ t Y x, ev 0 (π t Y x - π 0 Y x) = (t * ζ Y) • ev 0 x := by
  intro X ev
  have hlin (t : ℂ) : ∃ e : (X 0).V ≃ₗ[ℂ] (X t).V,
      e.toLinearMap.rTensor A ∘ₗ (X 0).coact = (X t).coact ∘ₗ e.toLinearMap ∧
      ∀ x, ev t (e x) = ev 0 x := by
    let _ := (X 0).coaction
    let _ := (X t).coaction
    obtain ⟨f, hf, hev⟩ := N.exists_parameterCompactEquiv_of_fixed_fibre hP (χ 0) Z
      (χ t) (hcompact 0) (hcompact t) (hF 0) (hF t)
    exact ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_coact, hev⟩
  choose E hE he using hlin
  refine ⟨E, hE, he, ?_, ?_⟩
  · intro t Y x
    exact N.parameterTransportedAction_affine hP Z hspan κ hκ χ E hE he ζ hζ hχ t Y x
  · intro t Y x
    exact N.parameterTransportedAction_evaluation hP Z hspan χ E hE he ζ hζ hχ t Y x

end ClassicalFPP.OrdinaryInduction.NormalizedData
