import AlgebraicFPP.UnitaryPolynomialPBW
import AlgebraicFPP.UnitaryTangentIntertwiner
import AlgebraicFPP.PieriTensorPolynomial

/-! The rational compact tensor map obtained from one matrix polynomial. -/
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

theorem lift_on_units (C : UnitaryMatrixCoordinates F)
    {T S : Representations.{0} K₀} (f : T.V →ₗ[ℂ] S.V)
    (h : ∀ (D : K) (i j : I), C.compactMatrixMap D = single i j 1 →
      ∀ y, f (T.action ((K₀).inclusion D) y) = S.action ((K₀).inclusion D) (f y)) :
    ∃ β : T ⟶ S, linearMap β = f := by
  apply C.lift_compact_tangent
  intro D y
  let l := f.comp ((LinearMap.applyₗ (R := ℂ) y).comp
    (T.action.comp (K₀).inclusion).toLinearMap)
  let r := (LinearMap.applyₗ (R := ℂ) (f y)).comp
    (S.action.comp (K₀).inclusion).toLinearMap
  apply sub_eq_zero.mp
  exact C.compact_extension (l - r) (fun X i j hx ↦ sub_eq_zero.mpr (h X i j hx y)) D

theorem CompactCoefficients.tensor (h : C.CompactCoefficients τ σ b)
    (P' : ℝ[X]) (m : ℕ) (u : (I) → (I) → (E₀ m).V)
    (hu : ∀ i j, (j₀ m) (u i j) = C.polynomialUnits P' i j) :
    ∃ β : σ.tangentObject P ⟶
        tensorProduct (τ.tangentObject P) ((Res).obj (E₀ m)) R.separates,
      linearMap β = coefficientTensor b u := by
  apply C.lift_on_units
  intro T i j hT y
  rw [tangentObject_action,tangent_tensor_action]
  exact (h T i j hT).tensor (C.polynomial_pbw_action P' m u hu T i j hT) y

end UnitaryMatrixCoordinates

end ClassicalFPP
