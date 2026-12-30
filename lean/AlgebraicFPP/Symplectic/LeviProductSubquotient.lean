import AlgebraicFPP.Symplectic.LieTensorProjection
import ClassicalFPP.SectionThreeLeviProductTransfer

/-! The first factor of a constituent of a tensor product. -/

noncomputable section

open Langlands.HarishChandra Langlands.RealCoveringGroups
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionThree

open SectionFour


variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R : P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [R₁ : P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [R₂ : P₂.Presentation]

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Pprod" => productPairCoordinates P₁ P₂


namespace LeviProductPresentation

open Representations

variable {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}
  (L : LeviProductPresentation Γ γ₁ γ₂ Z J W)

theorem tensorMap_bijective : Function.Bijective L.tensorMap :=
  L.into_bijective.comp L.tensor_bijective

theorem first_action (x : g₁) (v : J.V ⊗[ℂ] W.V) :
    L.tensorMap ((J.action x).rTensor W.V v) =
      Z.action (L.lie (x,0)) (L.tensorMap v) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    exact (map_zero (L.tensorMap.comp ((J.action x).rTensor W.V))).trans
      (map_zero ((Z.action (L.lie (x,0))).comp L.tensorMap)).symm
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul v w =>
    letI := productRationalTensor J.coaction W.coaction
    letI := L.productModule.coaction
    letI := corestrictRationalComodule («C» := B) («D» := Bprod)
      L.coordinates.toBialgHom.toCoalgHom Z.coaction
    have he := L.tensor_lie x 0 v w
    rw [map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero] at he
    rw [LinearMap.rTensor_tmul]
    exact (congrArg L.intoOriginal.toLinearMap he).trans (L.into_lie (x,0) _)

/-- A matrix coefficient on the other tensor factor gives a nonzero
map from the original product module to the first factor. -/
theorem first_map (hn : Nontrivial Z.V) :
    ∃ p : Z.V →ₗ[ℂ] J.V, (∃ v, p v ≠ 0) ∧
      ∀ x v, p (Z.action (L.lie (x,0)) v) = J.action x (p v) := by
  exact Z.tensor_first_map J (fun x ↦ L.lie (x,0)) L.tensorMap L.tensorMap_bijective
    (fun x v w ↦ by simpa only [LinearMap.rTensor_tmul] using L.first_action x (v ⊗ₜ[ℂ] w)) hn

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))]

/-- Suppose that the restriction of a representation to the first
Lie algebra embeds in a tensor product on which the second tensor
factor is trivial. Each corresponding irreducible first factor of
a product subquotient is a subquotient of the first tensorand. -/
theorem first_subquotient
    (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₁))
    (hc : ∀ x : ℂ ⊗[ℝ] A₁, x * x = x → x = 0 ∨ x = 1)
    (hJ : J.IsIrreducible) (hn : Nontrivial Z.V)
    (N : Representations.{0} P) (M : Representations.{0} P₁)
    (hs : IsSubquotient Z N)
    {V₂ : Type} [AddCommGroup V₂] [Module ℂ V₂]
    (E : N.V →ₗ[ℂ] M.V ⊗[ℂ] V₂) (hE : Function.Injective E)
    (hL : ∀ x u, E (N.action (L.lie (x,0)) u) = (M.action x).rTensor V₂ (E u)) :
    IsSubquotient J M := by
  exact Z.tensor_first_subquotient J (fun x ↦ L.lie (x,0)) L.tensorMap L.tensorMap_bijective
    (fun x v w ↦ by simpa only [LinearMap.rTensor_tmul] using L.first_action x (v ⊗ₜ[ℂ] w))
    hp hc hJ hn N M hs E hE hL

end LeviProductPresentation
end ClassicalFPP.SectionThree
