import SharedGK.Modules.Basic
import AlgebraicFPP.InductionStageScalarOnType
import AlgebraicFPP.CompactNaturalScalar
import AlgebraicFPP.CompositeEvaluation

/-! Equality of the return scalars for compact operations of every degree. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule RationalCoinduction
namespace InductionStage
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
local notation "C" => ℂ ⊗[ℝ] A
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "Res" => P.compactRestrictionFunctor
variable [FiniteDimensional ℂ g] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "hC" => R.separates
local notation "dp" => R.adjoint_differential
variable (Q : InductionStage P B)
local notation:max "E₀" m:arg => envelopingPBWPair P R.preservesBracket hC dp m
local notation:max "j₀" m:arg => envelopingPBWEmbedding P R.preservesBracket hC dp m
local notation:max "Eᶜ" n:arg => ⋀[ℂ]^n Q.compactDirections
local notation:max "ρ" X:arg m:arg => (UniversalEnvelopingAlgebra.lift ℂ (X).action).toLinearMap.comp (j₀ m)
local notation:max "Act" m:arg f:arg => Q.compactHom_envelopingPBWAction m f
local notation:max "HomK" τ:arg X:arg => ((τ).tangentObject P ⟶ (Res).obj (X))

/-- The same scalar for a pair of compact copies under every
composition through a finite part of the enveloping algebra. -/
def CommonScalar (Y X : Representations.{0} P) (τ : CompactType A)
    (g : HomK τ Y) (f : HomK τ X) : Prop :=
  ∀ (m : ℕ) (σ : CompactType A)
    (b : σ.tangentObject P ⟶ tensorProduct (τ.tangentObject P) ((Res).obj (E₀ m)) hC)
    (a : τ.tangentObject P ⟶ tensorProduct (σ.tangentObject P) ((Res).obj (E₀ m)) hC),
    ∃ c : ℂ, a ≫ Act m (b ≫ Act m g) = c • g ∧ a ≫ Act m (b ≫ Act m f) = c • f

theorem common_scalar {Y X : Representations.{0} P} {τ : CompactType A}
    (hm : τ.OccursOnce Y.coaction) (hX : Representations.IsSubquotient X Y)
    (f : HomK τ X) (hf : f ≠ 0) :
    ∃ g : HomK τ Y, g ≠ 0 ∧ Q.CommonScalar Y X τ g f := by
  obtain ⟨u,hu,he⟩ := hm.scalar_over_subquotient hX f hf
  refine ⟨u,hu,?_⟩
  intro m σ b a
  apply he (fun _ l ↦ a ≫ Act m (b ≫ Act m l))
  exact composite_evaluation_natural (Res)
    (U := τ.tangentObject P) (V := σ.tangentObject P)
    (U' := tensorProduct (τ.tangentObject P) ((Res).obj (E₀ m)) hC)
    (V' := tensorProduct (σ.tangentObject P) ((Res).obj (E₀ m)) hC)
    (fun _ l ↦ Q.compactHom_envelopingPBWAction m l)
    (fun _ l ↦ Q.compactHom_envelopingPBWAction m l)
    (fun _ _ l q ↦ Q.compactHom_envelopingPBWAction_postcompose m l q)
    (fun _ _ l q ↦ Q.compactHom_envelopingPBWAction_postcompose m l q) b a

end InductionStage

end ClassicalFPP
