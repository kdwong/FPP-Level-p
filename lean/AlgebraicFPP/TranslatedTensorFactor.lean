import AlgebraicFPP.CoveringCharacter
import AlgebraicFPP.NonzeroTensorComponent
import AlgebraicFPP.InfinitesimalTranslation
import ClassicalFPP.SectionSevenLeviCover

/-! Identification of a tensor factor by infinitesimal restriction with a scalar translation. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour SectionSeven CompactFactor

attribute [local instance 100] LieRing.ofAssociativeRing
variable {B h : Type} [CommRing B] [HopfAlgebra ℝ B] [LieRing h] [LieAlgebra ℂ h]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation] {p q : ℕ}
variable {D g : Type} [CommRing D] [HopfAlgebra ℂ D] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates D g} [P.Presentation]

variable {A₂ g₂ : Type} [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
  {N : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [N.Presentation] {Γ : PairConjugation P}
  {γ : PairConjugation Q} {δ : PairConjugation N}
  {Z : Representations.{0} P} {Y : Representations.{0} Q} {W : Representations.{0} N}
  {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {M : GKCoordinates (ℂ ⊗[ℝ] A) l} [M.Presentation]
  {γ₀ : PairConjugation M}

namespace SectionSeven.LeviCover

theorem translated_factor (L : LeviCover Γ γ δ Z Y W) (π : PairCover γ₀ γ)
    (hk : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B))]
    (X : Representations.{0} M) (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (ℓ : h →ₗ⁅ℂ⁆ ℂ) (hℓ : ∀ x, ℓ (γ.lie x) = -conj (ℓ x))
    (T : X.V →ₗ[ℂ] Z.V) (hT : T ≠ 0)
    (ht : ∀ x v, T (X.action (π.lie x) v) + ℓ x • T v = Z.action (L.map.lie (x,0)) (T v)) :
    ∃ χ : PairCharacter Q, χ.differential = ℓ ∧ χ.IsUnitary γ ∧
      Nonempty (π.shifted χ X ≅ Y) := by
  letI := productRationalTensor Y.coaction W.coaction
  letI := (L.map.pull Z).coaction
  have he (x : h) (v : Y.V) (w : W.V) :
      L.tensor.toLinearMap (Y.action x v ⊗ₜ[ℂ] w) =
        Z.action (L.map.lie (x,0)) (L.tensor.toLinearMap (v ⊗ₜ[ℂ] w)) := by
    have ha := L.action x 0 v w
    rw [map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero] at ha
    exact ha
  obtain ⟨b,hb,h⟩ := nonzero_first_component (fun x ↦ X.action (π.lie x))
    (fun x ↦ Y.action x) (fun x ↦ Z.action (L.map.lie (x,0))) ℓ
    L.tensor.toLinearMap L.bijective he T hT ht
  exact translation_of_lie_map hk γ ℓ hℓ (π.pull X) Y (π.pull_simple X hX) hY b hb h

end SectionSeven.LeviCover

end ClassicalFPP
