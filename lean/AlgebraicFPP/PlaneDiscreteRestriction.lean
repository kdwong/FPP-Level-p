import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRelativeDiagonal
import AlgebraicFPP.PlaneStationaryCoefficient
import AlgebraicFPP.PlaneStationaryIdeal
import AlgebraicFPP.PlaneInnerGraded
import AlgebraicFPP.PlaneLinearInduction

/-! The original discrete coefficient and the full linear comparison series. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
open PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}


namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q) (S : Signed R Q 1)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ))
    (hd : ∀ D, deriv c D = F.L (P.inclusion D))

variable [ρ : P.pairCoordinates.Presentation]
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x=x → x=0 ∨ x=1)


variable {n : ℕ} (b : Fin n ↪ Fin r)
    {y : Fin r → ℝ} (hy : ∀ i, 0 ≤ y i) (hb : ∀ i, i ∈ Set.range b ↔ 0 < y i)
local notation "ι" => Fin n × Bool
local notation "U₁" => (S.onList b).pair
local notation "M₁" => planeDiagonal (y ∘ b)
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)

variable {z : Fin r → ℝ} (hz : ∀ i, i ∉ Set.range b → z i = 0)


open ParityTensor

variable {H B m : Type} [CommRing H] [HopfAlgebra ℝ H] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing m] [LieAlgebra ℂ m]
    {N₁ : GKCoordinates (ℂ ⊗[ℝ] H) (SRV.elementCentralizer (planeDiagonal (y ∘ b)))}
    [N₁.Presentation] {N₂ : GKCoordinates B m} [N₂.Presentation]
    {N : NormalizedData N₁ N₂}
    {i : m →ₗ⁅ℂ⁆ SRV.elementCentralizer (planeDiagonal (y ∘ b))}

local notation "H₁" => ℂ ⊗[ℝ] H


variable {φ : WithConv (B →ₐ[ℂ] ℂ) →* ℤˣ}
    {ψ : WithConv ((ℂ ⊗[ℝ] H) →ₐ[ℂ] ℂ) →* ℤˣ}


open Representations SectionSeven.Orientation
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

structure LinearColumns (N : NormalizedData N₁ N₂)
    (i : m →ₗ⁅ℂ⁆ SRV.elementCentralizer (planeDiagonal (y ∘ b)))
    (z : Fin r → ℝ) (φ : (Gp B) →* ℤˣ) (ψ : (Gp (H₁)) →* ℤˣ) where
  K : ABPTV.CompactRealization H
  d : TauCeti.Comodule ℂ (H₁) ((ι) → ℂ)
  faithful : Function.Injective (array d)
  image : ∀ X, (∃ h, array d h = X) ↔ Xᵀ * X = 1 ∧ ⁅M₁,X⁆=0
  determinant : ∀ h, (array d h).det = signValue (ψ h)
  sign : ∀ k, ψ ((pointPullback N.parabolicData.compact.coordinate) k) = φ k
  small : ∀ h, ⁅planeDiagonal (z ∘ b),array d h⁆=0 ↔ ∃ k, h = (pointPullback N.parabolicData.compact.coordinate) k
  large_action : ColumnAction N₁ (SRV.elementCentralizer (M₁)).incl d
  small_action : ∀ k : Gp B, ∀ t, (i (atPoint k.ofConv N₂.adjoint t)).val =
      array d ((pointPullback N.parabolicData.compact.coordinate) k) * (i t).val * (array d ((pointPullback N.parabolicData.compact.coordinate) k))ᵀ
  skew : ∀ D, (deriv d D)ᵀ = -deriv d D

variable {x : Fin r → ℝ} [pm : (splitLevi P (F.H x)).Presentation]
    (Z₀ : Representations.{0} (splitLevi P (F.H x))) (Z : Representations.{0} N₂)

local notation "v₂" => rationalStabilizerRestriction P.adjoint (F.H x)
local notation "B₂" => rationalStabilizerCoordinate P.adjoint (F.H x)

/-- Restriction of the original tensor of planes and the residual spin
space to the selected factors. The ambient point must belong to the
connected simultaneous lift. The condition on its matrix alone would
also allow the other lift. -/
structure PlaneRestrictionData (A₀ : LinearColumns b N i z φ ψ)
    (Z₀ : Representations.{0} (splitLevi P (F.H x))) (Z : Representations.{0} N₂) where
  U : Type
  [add : AddCommGroup U]
  [space : Module ℂ U]
  rmap : Z₀.V →ₗ[ℂ] Z.V ⊗[ℂ] U
  inj : Function.Injective rmap
  point : ∀ w : Gp (B₂), ∀ k : Gp B, (U₁).SpecialPoint c ((pointPullback (v₂)) w) →
    array c ((pointPullback (v₂)) w) = (U₁).along (array A₀.d ((pointPullback N.parabolicData.compact.coordinate) k)) →
    ∀ v, rmap (atPoint w.ofConv Z₀.coaction v) = (atPoint k.ofConv Z.coaction).rTensor U (rmap v)
  action : ∀ u : SRV.elementCentralizer (F.H x), ∀ t, F.L u.val = (U₁).frame.gl (i t).val →
    ∀ v, rmap (Z₀.action u v) = (Z.action t).rTensor U (rmap v)

attribute [instance] PlaneRestrictionData.add PlaneRestrictionData.space

#print axioms PlaneRestrictionData.point
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
