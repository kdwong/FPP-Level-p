import AlgebraicFPP.CompactEnvelopingGeneration
import AlgebraicFPP.InductionStageDetection

/-! Induction and generation of a second compact type. -/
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

/-- Criterion for generation in terms of rational maps on the two
compact types and the exterior coefficient of the compact quotient. -/
theorem generates_of_cochains
    (Q : InductionStage P B) (d : ℕ) (U : Representations.{0} Q.parabolicPair)
    (n : ℕ) (τ σ : CompactType A)
    (b : σ.tangentObject P ⟶ tensorProduct (τ.tangentObject P)
      (P.compactRestrictionFunctor.obj
        (envelopingPBWPair P R.preservesBracket hC dp d)) hC)
    (hprev : ∀ i, i + 1 = n →
      letI := Q.exteriorCompact i
      letI := corestrictRationalComodule Q.compact.coordinate.toCoalgHom σ.action
      letI := tensor ℂ B (⋀[ℂ]^i Q.compactDirections) (Fin σ.dim → ℂ)
      letI := (Q.coinduction.obj U).coaction
      ∀ z : Hom ℂ B ((⋀[ℂ]^i Q.compactDirections) ⊗[ℂ] (Fin σ.dim → ℂ))
        (Q.coinduction.obj U).V, z = 0)
    (hact :
      letI := Q.exteriorCompact n
      letI := corestrictRationalComodule Q.compact.coordinate.toCoalgHom τ.action
      letI := tensor ℂ B (⋀[ℂ]^n Q.compactDirections) (Fin τ.dim → ℂ)
      letI := (Q.coinduction.obj U).coaction
      ∀ z : Hom ℂ B ((⋀[ℂ]^n Q.compactDirections) ⊗[ℂ] (Fin τ.dim → ℂ))
          (Q.coinduction.obj U).V, z ≠ 0 →
        ∃ (w : ⋀[ℂ]^n Q.compactDirections) (v' : Fin σ.dim → ℂ),
          TensorProduct.lift
            (((UniversalEnvelopingAlgebra.lift ℂ (Q.coinduction.obj U).action).toLinearMap.comp
              (envelopingPBWEmbedding P R.preservesBracket hC dp d)).flip ∘ₗ
              (z.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ w)) (linearMap b v') ≠ 0) :
    τ.Generates σ (Q.induced n U) := by
  refine Q.generates_of_enveloping d _ τ σ b ?_
  refine Q.compactCross_nonzero d (Q.coinduction.obj U) n
    (τ.tangentObject P) (σ.tangentObject P) b ?_ ?_
  · rw [σ.tangentObject_coaction P]
    exact hprev
  rw [τ.tangentObject_coaction P]
  exact hact

end InductionStage

end ClassicalFPP
