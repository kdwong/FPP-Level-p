import AlgebraicFPP.CoverDescendingType
import ClassicalFPP.SectionSevenLeviCover

/-! A descended compact factor supplies the ordinary summand in a Levi restriction. -/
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

/-- A first compact type descending up to a character produces
a nonzero copy of the translated ordinary module in the Levi module. -/
theorem first_ordinary (L : LeviCover Γ γ δ Z Y W) (π : PairCover γ₀ γ)
    (hk : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B))]
    (χ : PairCharacter Q) (τ : CompactType A) (ho : (π.shiftedType χ τ).Occurs Y.coaction)
    (hY : Y.IsIrreducible) (hc : Y.IsHarishChandra) (hZ : Nontrivial Z.V) :
    ∃ X : Representations.{0} M, X.IsIrreducible ∧ X.IsHarishChandra ∧
      ∃ T : X.V →ₗ[ℂ] Z.V, T ≠ 0 ∧ ∀ x v, T (X.action (π.lie x) v) +
        χ.differential x • T v = Z.action (L.map.lie (x,0)) (T v) := by
  obtain ⟨X,hX,hh,e,he⟩ := π.of_translated_type χ hk Y hY hc τ ho
  letI := productRationalTensor Y.coaction W.coaction
  letI := (L.map.pull Z).coaction
  let f : Y.V ⊗[ℂ] W.V →ₗ[ℂ] Z.V := L.tensor.toLinearMap
  obtain ⟨y,w,hw⟩ : ∃ y w, f (y ⊗ₜ[ℂ] w) ≠ 0 := by
    by_contra! hz
    have h : f = 0 := TensorProduct.ext' hz
    letI := hZ
    obtain ⟨z,hz⟩ := exists_ne (0 : Z.V)
    obtain ⟨v,hv⟩ := (show Function.Surjective f from L.bijective.2) z
    exact hz (hv.symm.trans (LinearMap.congr_fun h v))
  let b := f.comp ((TensorProduct.mk ℂ Y.V W.V).flip w)
  refine ⟨X,hX,hh,b.comp e.toLinearMap,?_,?_⟩
  · intro hz
    obtain ⟨v,rfl⟩ := e.surjective y
    exact hw (LinearMap.congr_fun hz v)
  intro x v
  change b (e (X.action (π.lie x) v)) + χ.differential x • b (e v) =
    Z.action (L.map.lie (x,0)) (b (e v))
  rw [← map_smul,← map_add,he]
  have ha := L.action x 0 (e v) w
  rw [map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero] at ha
  exact ha

end SectionSeven.LeviCover

end ClassicalFPP
