import AlgebraicFPP.Symplectic.QuaternionicLowerCharacter
import AlgebraicFPP.Symplectic.QuaternionicAxes
import ClassicalFPP.ExternalQuaternionicParameters

/-! Restricting the lowest-type parameter along a union of complete fibres. -/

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


open Langlands.HarishChandra
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

/-- The inclusion of retained coordinates is closed under equality
of content. Thus it selects whole general linear factors. -/
def lowerSelection {flip : Bool} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
    (he : RowAxes flip e) {S : Set ℝ} (hsel : ∀ i, (c) i ∈ S ↔ i ∈ Set.range e)
    (hc : (c₁) = (c) ∘ e) : Fibre.Selection (c) (c₁) where
  axis := e
  inj := he.injective
  weight k := (congrFun hc k).symm
  full i k hik := (hsel i).mp (by
    rw [hik,hc,Function.comp_apply]
    exact (hsel (e k)).mpr ⟨k,rfl⟩)

variable {X : HC.{0} (quaternionicSymplecticPresentation p q).pair}
  {Y : HC.{0} (quaternionicSymplecticPresentation r t).pair}
  (Z : ABPTV.CorrespondingLeviDatum
    (quaternionicContentBottomLayerCartan α β hα hβ i₀) X
    (originalQuaternionicRowWeight p q α β) (originalQuaternionicContentWeight p q α β))
  (Z₁ : ABPTV.CorrespondingLeviDatum
    (quaternionicContentBottomLayerCartan γ η hγ hη k₀) Y
    (originalQuaternionicRowWeight r t γ η) (originalQuaternionicContentWeight r t γ η))

/-- A quotient map of the inducing modules as modules for the retained
fine Levi suffices for restriction of the full parameter. The Weyl
permutation occurs within the fibres and leaves the two row multisets
and the joint multiset of content and deviation unchanged. -/
theorem lower_parameter (d : Fibre.Selection (c) (c₁))
    {flip : Bool} (he : RowAxes flip d.axis)
    {S : Set ℝ} (hS : IsLowerSet S)
    (hsel : ∀ i, (c) i ∈ S ↔ i ∈ Set.range d.axis)
    (g : Z.inducing.V →ₗ[ℂ] Z₁.inducing.V) (hg : Function.Surjective g)
    (hL : ∀ x v, g (Z.inducing.action (d.inclusion (D) (D₁) x) v) = Z₁.inducing.action x (g v))
    {f : CartanData} (hr : ∀ i, ((b).repr (Z.parameter + (Q).rhoU) i).im = 0)
    (rows : f.Rows (c))
    (spec : f.Spectrum (c) (fun i ↦ ((b).repr (Z.parameter + (Q).rhoU) i).re)) :
    HasFineRows γ η hγ hη Y ((f.restrict S).orient flip) := by
  obtain ⟨σ,hσ,ht⟩ := lower_character α β hα hβ i₀ γ η hγ hη k₀ d hS hsel
    Z.inducing Z.parameter Z.character Z₁.inducing Z₁.irreducible.1 Z₁.parameter
    Z₁.character g hg hL
  refine ⟨k₀,Z₁,fun k ↦ ?_,?_,?_⟩
  · rw [ht]
    exact hr _
  · have hc : (c) ∘ d.axis = (c₁) := funext d.weight
    exact hc ▸ rows.on_axes he hsel
  have hmem (i) : (c) i ∈ S ↔ i ∈ Set.range (d.axis ∘ σ) := by
    rw [hsel]
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨σ.symm k,by simp⟩
    · rintro ⟨k,rfl⟩
      exact ⟨σ k,rfl⟩
  have hc : (c) ∘ (d.axis ∘ σ) = (c₁) :=
    funext fun k ↦ (d.weight (σ k)).trans (hσ k)
  have hv : (fun i ↦ ((b).repr (Z.parameter + (Q).rhoU) i).re) ∘ (d.axis ∘ σ) =
      (fun k ↦ ((b₁).repr (Z₁.parameter + (Q₁).rhoU) k).re) :=
    funext fun k ↦ congrArg Complex.re (ht k).symm
  have hs := spec.on_axes (d.axis ∘ σ) (d.inj.comp σ.injective) hmem flip
  rw [hc,hv] at hs
  exact hs

end ClassicalFPP.SectionFive.Contents
