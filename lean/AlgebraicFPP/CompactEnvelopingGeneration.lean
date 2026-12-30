import AlgebraicFPP.CompactNaturalGeneration
import AlgebraicFPP.InductionStageEnveloping

/-! Compact generation by a finite part of the universal enveloping algebra. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule
namespace InductionStage
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
local notation "C" => ℂ ⊗[ℝ] A
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "Res" => P.compactRestrictionFunctor
variable [FiniteDimensional ℂ g] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (Q : InductionStage P B) (d : ℕ)
local notation "hC" => R.separates
local notation "dp" => R.adjoint_differential
local notation "E" => envelopingPBWPair P R.preservesBracket hC dp d
local notation "Eₖ" => (Res).obj E
local notation:max "Act" f:arg => Q.compactHom_envelopingPBWAction d f

/-- The zero multiplicity map is annihilated by enveloping evaluation. -/
theorem enveloping_zero (T : Representations.{0} K) (X : Representations.{0} P) :
    Q.compactHom_envelopingPBWAction d (0 : T ⟶ (Res).obj X) = 0 := by
  apply hom_ext
  apply TensorProduct.ext'
  intro v u
  refine (Q.compactHom_envelopingPBWAction_apply d (X := X) (T := T) 0 v u).trans ?_
  erw [linearMap_zero,LinearMap.zero_apply,map_zero]

/-- A compact intertwiner with a finite part of the enveloping algebra
realizes generation whenever it acts nontrivially on every source copy. -/
theorem generates_of_enveloping
    (X : Representations.{0} P) (τ σ : CompactType A)
    (b : σ.tangentObject P ⟶ tensorProduct (τ.tangentObject P) Eₖ hC)
    (h : ∀ f : τ.tangentObject P ⟶ (Res).obj X, f ≠ 0 → b ≫ Act f ≠ 0) :
    τ.Generates σ X := by
  apply CompactType.generates_of_natural τ σ X (fun _ f ↦ b ≫ Act f) _ _ h
  · intro Y
    rw [Q.enveloping_zero,Limits.comp_zero]
  intro N Y f q
  rw [Q.compactHom_envelopingPBWAction_postcompose,Category.assoc]

end InductionStage

end ClassicalFPP
