import AlgebraicFPP.CoverOrdinaryRestriction
import AlgebraicFPP.CharacterOnFirst

/-! The tensor equivalence after character descent on the first factor. -/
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

/-- The translated ordinary first factor and the unchanged second
factor together give an equivalence of the full underlying modules. -/
theorem translated_tensor (L : LeviCover Γ γ δ Z Y W) (π : PairCover γ₀ γ)
    (χ : PairCharacter Q) (X : Representations.{0} M)
    (e : X.V ≃ₗ[ℂ] Y.V)
    (he : ∀ x w, e (X.action (π.lie x) w) + χ.differential x • e w = Y.action x (e w)) :
    ∃ a : Z.V ≃ₗ[ℂ] X.V ⊗[ℂ] W.V, ∀ z : h × g₂, ∀ v,
      a (Z.action (L.map.lie z) v) + (inversePairCharacter (χ.onFirst N)).differential z • a v =
        (productPairTensor M N (inferInstance : (productPairCoordinates M N).Presentation).separates
          X W).action (π.lie z.1,z.2) (a v) := by
  letI := productRationalTensor Y.coaction W.coaction
  letI := (L.map.pull Z).coaction
  let f : Y.V ⊗[ℂ] W.V ≃ₗ[ℂ] Z.V := LinearEquiv.ofBijective L.tensor.toLinearMap L.bijective
  let t := (TensorProduct.congr e (LinearEquiv.refl ℂ W.V)).trans f
  let R := productPairTensor M N
    (inferInstance : (productPairCoordinates M N).Presentation).separates X W
  have h (z : h × g₂) (w : X.V ⊗[ℂ] W.V) :
      t (R.action (π.lie z.1,z.2) w) + χ.differential z.1 • t w =
        Z.action (L.map.lie z) (t w) := by
    let D₀ : Module.End ℂ (X.V ⊗[ℂ] W.V) := R.action (π.lie z.1,z.2)
    have hu : t.toLinearMap.comp D₀ + χ.differential z.1 • t.toLinearMap =
        (Z.action (L.map.lie z)).comp t.toLinearMap := by
      apply TensorProduct.ext'
      intro v w
      change t (X.action (π.lie z.1) v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] W.action z.2 w) +
        χ.differential z.1 • t (v ⊗ₜ[ℂ] w) = Z.action (L.map.lie z) (t (v ⊗ₜ[ℂ] w))
      rw [map_add]
      change f (e (X.action (π.lie z.1) v) ⊗ₜ[ℂ] w) + f (e v ⊗ₜ[ℂ] W.action z.2 w) +
        χ.differential z.1 • f (e v ⊗ₜ[ℂ] w) = _
      rw [add_right_comm,← map_smul,← map_add,TensorProduct.smul_tmul',
        ← TensorProduct.add_tmul,he,← map_add]
      exact L.action z.1 z.2 (e v) w
    exact LinearMap.congr_fun hu w
  refine ⟨t.symm,?_⟩
  intro z v
  apply t.injective
  rw [map_add,map_smul,t.apply_symm_apply,PairCharacter.inverse_onFirst_apply,neg_smul,
    t.apply_symm_apply,← sub_eq_add_neg]
  have hx := h z (t.symm v)
  rw [t.apply_symm_apply] at hx
  exact (eq_sub_of_add_eq hx).symm

end SectionSeven.LeviCover

end ClassicalFPP
