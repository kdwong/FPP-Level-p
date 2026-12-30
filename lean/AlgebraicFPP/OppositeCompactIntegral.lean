import AlgebraicFPP.AffineOrdinaryInduction

/-! The mixed form of normalized algebraic induction from the invariant integral at zero. -/

noncomputable section

open CategoryTheory Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : Representations.{u} L)

local notation "p" => N.parabolicData.parabolic


variable {K : Type*} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
  {g₀ : Type*} [AddCommGroup g₀] [Module ℝ g₀] (i : g₀ →ₗ[ℝ] g)

local notation "I" χ:max => ((N.parameterFunctor χ hP).obj Z)
local notation "ev" χ:max => (N.parameterEvaluation hP χ Z)

/-- The positive compact integral on a specified ordinary induction is
invariant under the real Lie algebra and the compact group. -/
def HasPositiveEvaluationForm (χ : PairCharacter N.parabolicData.parabolicPair) : Prop :=
  ∃ (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (Λ : (K → ℂ) →ₗ[ℂ] ℂ)
    (H : (I χ).V →ₗ⋆[ℂ] (I χ).V →ₗ[ℂ] ℂ),
    (∀ x ≠ 0, 0 < (H x x).re) ∧
    (∀ x y, H x y = Λ (fun k ↦ b
      ((ev χ) (atPoint (κ k).ofConv (I χ).coaction x))
      ((ev χ) (atPoint (κ k).ofConv (I χ).coaction y)))) ∧
    (∀ k x y, H (atPoint (κ k).ofConv (I χ).coaction x)
      (atPoint (κ k).ofConv (I χ).coaction y) = H x y) ∧
    ∀ Y x y, H ((I χ).action (i Y) x) y + H x ((I χ).action (i Y) y) = 0

/-- The mixed pairing at two parameters is invariant and has zero
left radical. Neither module is assumed to be irreducible. -/
def HasOppositeEvaluationPairing (χ ψ : PairCharacter N.parabolicData.parabolicPair) : Prop :=
  ∃ B : (I χ).V →ₗ⋆[ℂ] (I ψ).V →ₗ[ℂ] ℂ,
    B.SeparatingLeft ∧
    (∀ k x y, B (atPoint (κ k).ofConv (I χ).coaction x)
      (atPoint (κ k).ofConv (I ψ).coaction y) = B x y) ∧
    ∀ Y x y, B ((I χ).action (i Y) x) y + B x ((I ψ).action (i Y) y) = 0

/-- On an affine line of characters with real varying differential
the integral at the origin determines the invariant mixed pairing
of the two opposite inductions. -/
theorem hasOppositeEvaluationPairing_of_zero
    (hspan : (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (a : K → g₀ → g₀) (hi : ∀ k Y, atPoint (κ k).ofConv P.adjoint (i Y) = i (a k Y))
    (χ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (hc : N.CompactAlong hP Z χ) (ζ : Module.Dual ℂ g)
    (hζ : ∀ D, ζ (P.inclusion D) = 0)
    (hχ : ∀ (t : ℂ) (Y : p), (χ t).differential Y - (χ 0).differential Y = t * ζ Y.val)
    (hr : ∀ Y, (ζ (i Y)).im = 0)
    (h₀ : N.HasPositiveEvaluationForm hP Z κ i (χ 0)) :
    N.HasOppositeEvaluationPairing hP Z κ i (χ 1) (χ (-1)) := by
  obtain ⟨b, Λ, H, hp, hb, hk, hl⟩ := h₀
  obtain ⟨E, hE, he, hu⟩ := hc
  have he' (t : ℂ) (x : (I (χ 0)).V) : (ev (χ t)) (E t x) = (ev (χ 0)) x :=
    LinearMap.congr_fun (he t) x
  have hE₀ : E 0 = LinearEquiv.refl ℂ _ := by
    have hid := hu 0 LinearMap.id
      (by rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id])
      (LinearMap.comp_id _)
    exact LinearEquiv.ext fun x ↦ LinearMap.congr_fun hid.symm x
  have hl' (Y : g₀) (x y : (I (χ 0)).V) :
      H (N.parameterTransportedAction hP Z χ E 0 (i Y) x) y +
        H x (N.parameterTransportedAction hP Z χ E 0 (i Y) y) = 0 := by
    change H ((E 0).symm ((I (χ 0)).action (i Y) (E 0 x))) y +
      H x ((E 0).symm ((I (χ 0)).action (i Y) (E 0 y))) = 0
    rw [hE₀]
    exact hl Y x y
  obtain ⟨B, _, hB, hK, hL⟩ := N.exists_ordinaryOppositePairing hP Z hspan κ hκ χ E hE he'
    ζ hζ hχ i a hi hr b Λ H hp hb hk hl'
  exact ⟨B, hB, hK, hL⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
