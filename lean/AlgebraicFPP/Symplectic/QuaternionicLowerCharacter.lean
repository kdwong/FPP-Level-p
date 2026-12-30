import AlgebraicFPP.Symplectic.QuaternionicAxisOrder
import AlgebraicFPP.Symplectic.FibreSubmodule
import AlgebraicFPP.Symplectic.QuaternionicLevis

/-! Restriction of the joint, shifted coordinates of a quaternionic content parameter. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
open PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))
open SymplecticSum

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "j" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "a" => coordinateBasis p q

local notation "D" => realization α β hα hβ i₀
variable (γ : Weight r) (η : Weight t) (hγ : Antitone γ) (hη : Antitone η)
  (k₀ : Fin r ⊕ Fin t)
local notation "J" => Fin r ⊕ Fin t
local notation "c₁" => quaternionicContentCoordinates γ η
local notation "Q₁" => quaternionicContentProperParabolic γ η hγ hη k₀
local notation "b₁" => originalQuaternionicFullWeightBasis r t
local notation "a₁" => coordinateBasis r t
local notation "D₁" => realization γ η hγ hη k₀


/-- On each retained content fibre the two parameters agree up
to permutation, with the normalizing radical half-sums restored. -/
theorem lower_character (d : Fibre.Selection (c) (c₁))
    {S : Set ℝ} (hS : IsLowerSet S)
    (hsel : ∀ i, (c) i ∈ S ↔ i ∈ Set.range d.axis)
    (X : Representations.{0} (Q).leviPair) (ψ : Dual ℂ (Q).C.h)
    (hX : (Q).HasLeviInfinitesimalCharacter X ψ)
    (Y : Representations.{0} (Q₁).leviPair) (hn : Nontrivial Y.V)
    (ξ : Dual ℂ (Q₁).C.h) (hY : (Q₁).HasLeviInfinitesimalCharacter Y ξ)
    (f : X.V →ₗ[ℂ] Y.V) (hf : Function.Surjective f)
    (hL : ∀ x v, f (X.action (d.inclusion (D) (D₁) x) v) = Y.action x (f v)) :
    ∃ σ : Equiv.Perm J, (∀ k, (c₁) (σ k) = (c₁) k) ∧
      ∀ k, (b₁).repr (ξ + (Q₁).rhoU) k = (b).repr (ψ + (Q).rhoU) (d.axis (σ k)) := by
  obtain ⟨σ,hσ,ht⟩ := d.quotient_coordinates (Q) (Q₁) (D) (D₁) (a) (a₁)
    (matrix_unit α β hα hβ i₀) (matrix_unit γ η hγ hη k₀)
    (diagonal α β hα hβ i₀ _) (heights_injective α β hα hβ i₀)
    (coordinate_order γ η hγ hη k₀) X ψ hX Y hn ξ hY (diagonal γ η hγ hη k₀) f hf hL
  have hc : (c₁) = (c) ∘ d.axis := funext fun k ↦ (d.weight k).symm
  refine ⟨σ,hσ,fun k ↦ ?_⟩
  simp only [map_add,Finsupp.add_apply]
  exact congrArg₂ (· + ·) (ht k)
    (lower_rho α β hα hβ i₀ γ η hγ hη k₀ d.inj hS hsel hc hσ k)

end ClassicalFPP.SectionFive.Contents
