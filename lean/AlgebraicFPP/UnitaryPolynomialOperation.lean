import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryPolynomialTensor
import AlgebraicFPP.UnitaryWeightedAction
import AlgebraicFPP.InductionStageEnveloping

/-! Evaluation of the compact polynomial tensor on coefficients and on a module. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}
open Representations Polynomial TauCeti.UniversalEnvelopingAlgebra
local notation:max "E₀" m:arg => envelopingPBWPair P R.preservesBracket R.separates R.adjoint_differential m
local notation:max "j₀" m:arg => envelopingPBWEmbedding P R.preservesBracket R.separates R.adjoint_differential m
local notation "Res" => P.compactRestrictionFunctor
local notation "K₀" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ (L := g)

variable {m : ℕ} {P' : ℝ[X]} {u : (Fin (p+q)) → (Fin (p+q)) → (envelopingPBWPair P R.preservesBracket R.separates R.adjoint_differential m).V}
  {β : σ.tangentObject P ⟶ tensorProduct (τ.tangentObject P) ((P.compactRestrictionFunctor).obj (envelopingPBWPair P R.preservesBracket R.separates R.adjoint_differential m)) R.separates}
  (hu : ∀ i j, (envelopingPBWEmbedding P R.preservesBracket R.separates R.adjoint_differential m) (u i j) = C.polynomialUnits P' i j)
  (hb : linearMap β = coefficientTensor b u)

include hu hb

theorem polynomial_operation {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ Y) (l : (Vᶜ τ) →ₗ[ℂ] Y) :
    let a := (UniversalEnvelopingAlgebra.lift ℂ ρ).toLinearMap.comp (j₀ m)
    TensorProduct.lift (a.flip ∘ₗ l) ∘ₗ linearMap β =
      entryAction b (C.evaluatedEntries ρ P') l := by
  intro a
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply,hb,coefficientTensor_apply,entryAction_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TensorProduct.lift.tmul,LinearMap.comp_apply,LinearMap.flip_apply]
  change UniversalEnvelopingAlgebra.lift ℂ ρ ((j₀ m) (u i j)) (l (b i j y)) = _
  rw [hu]
  rfl

theorem polynomial_multiplicity [FiniteDimensional ℂ g] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : InductionStage P B) (X : Representations.{0} P) (f : τ.tangentObject P ⟶ (Res).obj X) :
    linearMap (β ≫ Q.compactHom_envelopingPBWAction m f) =
      entryAction b (C.evaluatedEntries X.action P') (linearMap f) := by
  let a := (UniversalEnvelopingAlgebra.lift ℂ X.action).toLinearMap.comp (j₀ m)
  let L : (Vᶜ τ) ⊗[ℂ] (E₀ m).V →ₗ[ℂ] X.V := TensorProduct.lift (a.flip ∘ₗ linearMap f)
  have hL : linearMap (Q.compactHom_envelopingPBWAction m f) = L := by
    apply TensorProduct.ext'
    intro t z
    exact Q.compactHom_envelopingPBWAction_apply m f t z
  have hc := congrArg (fun J ↦ J.comp (linearMap β)) hL
  exact hc.trans (C.polynomial_operation hu hb X.action (linearMap f))

end UnitaryMatrixCoordinates

end ClassicalFPP
