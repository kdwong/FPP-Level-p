import SharedGK.Modules.Basic
import AlgebraicFPP.InductionStageReturnEvaluation
import AlgebraicFPP.CompactTangentObject

/-! Evaluation of return operations on a fixed cochain of a compact type. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 2750000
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

/-- The value of a compact coefficient on one exterior vector. The
coefficient is fixed before the degree of the operation is chosen. -/
def ScalarEvaluation (X : Representations.{0} Q.ambientPair) (n : ℕ)
    (τ : CompactType A) (f : τ.tangentObject P ⟶ (Res).obj ((Q.derived n).obj X))
    (l : (Fin τ.dim → ℂ) →ₗ[ℂ] X.V) : Prop :=
  ∀ (m : ℕ) (σ : CompactType A)
    (b : σ.tangentObject P ⟶ tensorProduct (τ.tangentObject P) ((Res).obj (E₀ m)) hC)
    (a : τ.tangentObject P ⟶ tensorProduct (σ.tangentObject P) ((Res).obj (E₀ m)) hC)
    (c : ℂ), a ≫ Act m (b ≫ Act m f) = c • f →
    ∀ x : Fin τ.dim → ℂ,
      let l' := TensorProduct.lift ((ρ X m).flip ∘ₗ l) ∘ₗ linearMap b
      TensorProduct.lift ((ρ X m).flip ∘ₗ l') (linearMap a x) = c • l x

theorem scalar_on_type
    (X : Representations.{0} Q.ambientPair) (n : ℕ) (τ : CompactType A)
    (hprev : ∀ i, i + 1 = n →
      letI := Q.exteriorCompact i
      letI := corestrictRationalComodule Q.compact.coordinate.toCoalgHom τ.action
      letI := tensor ℂ B (Eᶜ i) (Fin τ.dim → ℂ)
      letI := X.coaction
      ∀ z : Hom ℂ B ((Eᶜ i) ⊗[ℂ] (Fin τ.dim → ℂ)) X.V, z = 0)
    (f : τ.tangentObject P ⟶ (Res).obj ((Q.derived n).obj X)) (hf : f ≠ 0) :
    letI := Q.exteriorCompact n
    letI := corestrictRationalComodule Q.compact.coordinate.toCoalgHom τ.action
    letI := tensor ℂ B (Eᶜ n) (Fin τ.dim → ℂ)
    letI := X.coaction
    ∃ z : Hom ℂ B ((Eᶜ n) ⊗[ℂ] (Fin τ.dim → ℂ)) X.V, z ≠ 0 ∧
      ∀ w : Eᶜ n, Q.ScalarEvaluation X n τ f (z.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ w) := by
  have hp : ∀ i, i + 1 = n →
      letI := Q.exteriorCompact i
      letI : TauCeti.Comodule ℂ B (Fin τ.dim → ℂ) := corestrictRationalComodule Q.compact.coordinate.toCoalgHom (τ.tangentObject P).coaction
      letI := tensor ℂ B (Eᶜ i) (Fin τ.dim → ℂ)
      letI := X.coaction
      ∀ z : Hom ℂ B ((Eᶜ i) ⊗[ℂ] (Fin τ.dim → ℂ)) X.V, z = 0 := by
    rw [τ.tangentObject_coaction P]
    exact hprev
  suffices h :
    letI := Q.exteriorCompact n
    letI : TauCeti.Comodule ℂ B (Fin τ.dim → ℂ) := corestrictRationalComodule Q.compact.coordinate.toCoalgHom (τ.tangentObject P).coaction
    letI := tensor ℂ B (Eᶜ n) (Fin τ.dim → ℂ)
    letI := X.coaction
    ∃ z : Hom ℂ B ((Eᶜ n) ⊗[ℂ] (Fin τ.dim → ℂ)) X.V, z ≠ 0 ∧
      ∀ w : Eᶜ n, Q.ScalarEvaluation X n τ f (z.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ w) by
    rw [τ.tangentObject_coaction P] at h
    exact h
  letI := Q.exteriorCompact n
  letI : TauCeti.Comodule ℂ B (Fin τ.dim → ℂ) := corestrictRationalComodule Q.compact.coordinate.toCoalgHom (τ.tangentObject P).coaction
  letI := tensor ℂ B (Eᶜ n) (Fin τ.dim → ℂ)
  letI := X.coaction
  obtain ⟨z,hz,he⟩ := Q.scalar_representative X n (τ.tangentObject P) hp f hf
  refine ⟨Q.compactCochainEquiv _ X n z,hz,?_⟩
  intro w m σ b a c hc x
  exact Q.compactCross_return_eval m X n (τ.tangentObject P) (σ.tangentObject P)
    b a f z he c hc w x

end InductionStage

end ClassicalFPP
