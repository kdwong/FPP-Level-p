import SharedGK.Modules.Basic
import AlgebraicFPP.TensorSimpleLeft
import ClassicalFPP.ConnectedLieSubspaces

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
attribute [local instance 100] LieRing.ofAssociativeRing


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

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]

include L in
/-- For a connected Levi the factors of any realization as an
exterior tensor product of nonzero modules are irreducible if
the original Levi module is irreducible. Here the assertion is
made for the first factor. -/
theorem first_irreducible_of_connected
    (hp : AlgebraicPointsSeparate B)
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (hZ : Z.IsIrreducible) (hW : Nontrivial W.V) :
    J.IsIrreducible := by
  obtain ⟨f,⟨v,hv⟩,_⟩ := L.first_map hZ.1
  letI : Nontrivial J.V := ⟨f v,0,hv⟩
  letI := J.coaction
  let e := LinearEquiv.ofBijective L.tensorMap L.tensorMap_bijective
  have he (x : g₁) (y : g₂) (u : J.V) (w : W.V) :
      Z.action (L.lie (x,y)) (e (u ⊗ₜ[ℂ] w)) =
        e (J.action x u ⊗ₜ[ℂ] w + u ⊗ₜ[ℂ] W.action y w) := by
    letI := productRationalTensor J.coaction W.coaction
    letI := L.productModule.coaction
    letI := corestrictRationalComodule («C» := B) («D» := Bprod)
      L.coordinates.toBialgHom.toCoalgHom Z.coaction
    exact ((congrArg L.intoOriginal.toLinearMap (L.tensor_lie x y u w)).trans
      (L.into_lie (x,y) _)).symm
  have ht (T : Submodule ℂ Z.V) (hT : ∀ z w, w ∈ T → Z.action z w ∈ T) :
      T = ⊥ ∨ T = ⊤ := by
    letI : LieRingModule g Z.V := LieRingModule.compLieHom Z.V Z.action
    letI : LieModule ℂ g Z.V := LieModule.compLieHom Z.V Z.action
    letI : LieModule.IsIrreducible ℂ g Z.V := Z.lieIrreducible_of_connected hp hc hZ
    let N : LieSubmodule ℂ g Z.V := { T with lie_mem := fun {x m} h ↦ hT x m h }
    exact (IsSimpleOrder.eq_bot_or_eq_top N).imp
      (fun h ↦ congrArg LieSubmodule.toSubmodule h)
      (fun h ↦ congrArg LieSubmodule.toSubmodule h)
  refine ⟨inferInstance, fun S hS ↦ ?_⟩
  exact (tensor_factor_simple_left J.action W.action Z.action L.lie L.lie.surjective e he hW
    ht S.toSubmodule hS).imp TauCeti.Subcomodule.toSubmodule_eq_bot.mp
      TauCeti.Subcomodule.toSubmodule_eq_top.mp

end LeviProductPresentation
end ClassicalFPP.SectionThree
