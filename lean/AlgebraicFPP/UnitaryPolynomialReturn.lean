import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryPolynomialOperation
import AlgebraicFPP.InductionStageScalarOnType

/-! The scalar from two compact polynomial operations on one cochain. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4400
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
variable [FiniteDimensional ℂ g] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {S : InductionStage P B} {Y : Representations.{0} S.ambientPair} {n : ℕ}
  {m : ℕ} {P' : ℝ[X]} {u : (Fin (p+q)) → (Fin (p+q)) → (envelopingPBWPair P R.preservesBracket R.separates R.adjoint_differential m).V}
local notation:max "HomK" τ:arg X:arg => ((τ).tangentObject P ⟶ (Res).obj (X))
local notation:max "Act" m:arg f:arg => S.compactHom_envelopingPBWAction m f

/-- If the return through the second compact type acts by a scalar,
then the weighted product acts by that scalar on the initial vector. -/
theorem return_value
    {c : (I) → (I) → (Vᶜ τ) →ₗ[ℂ] (Vᶜ σ)}
    {x : Vᶜ τ} {φ : Module.Dual ℂ (Vᶜ τ)}
    {w : Fin d.length → Fin d.length → ℝ}
    (hproj : ∀ u v l m, φ (b l m (c v u x)) =
      if u = l ∧ v = m then
        if raisedRow p q r u = true ∧ raisedRow p q r v = false then
          (w (d.coordinateBlock v) (d.coordinateBlock u) : ℂ) else 0
      else 0)
    (hφ : φ x = 1) (v : Y.V) (f : HomK τ ((S.derived n).obj Y))
    (hf : S.ScalarEvaluation Y n τ f (φ.smulRight v))
    (hu : ∀ i j, (j₀ m) (u i j) = C.polynomialUnits P' i j)
    {β : σ.tangentObject P ⟶ tensorProduct (τ.tangentObject P) ((Res).obj (E₀ m)) R.separates}
    {γ : τ.tangentObject P ⟶ tensorProduct (σ.tangentObject P) ((Res).obj (E₀ m)) R.separates}
    (hb : linearMap β = coefficientTensor b u)
    (hc : linearMap γ = coefficientTensor c u)
    (z : ℂ) (hz : γ ≫ Act m (β ≫ Act m f) = z • f) :
    UniversalEnvelopingAlgebra.lift ℂ Y.action (weightedProduct C d r w P') v = z • v := by
  let l := φ.smulRight v
  let E := C.evaluatedEntries Y.action P'
  let a := (UniversalEnvelopingAlgebra.lift ℂ Y.action).toLinearMap.comp (j₀ m)
  have ht : (TensorProduct.lift (a.flip ∘ₗ
      (TensorProduct.lift (a.flip ∘ₗ l) ∘ₗ linearMap β)) ∘ₗ linearMap γ) x = z • l x :=
    hf m σ β γ z hz x
  have h₁ : TensorProduct.lift (a.flip ∘ₗ l) ∘ₗ linearMap β = entryAction b E l :=
    polynomial_operation hu hb Y.action l
  have h₂ : TensorProduct.lift (a.flip ∘ₗ entryAction b E l) ∘ₗ linearMap γ =
      entryAction c E (entryAction b E l) := polynomial_operation hu hc Y.action _
  have h₃ : entryAction c E (entryAction b E l) x =
      UniversalEnvelopingAlgebra.lift ℂ Y.action (weightedProduct C d r w P') v :=
    C.weighted_evaluation hproj Y.action P' l v (fun _ ↦ rfl)
  rw [h₁,h₂] at ht
  have hx : l x = v := by
    change φ x • v = v
    rw [hφ,one_smul]
  exact h₃.symm.trans (ht.trans (congrArg (fun w : Y.V ↦ z • w) hx))

end UnitaryMatrixCoordinates

end ClassicalFPP
