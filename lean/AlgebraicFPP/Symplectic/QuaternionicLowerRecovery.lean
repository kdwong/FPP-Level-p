import AlgebraicFPP.Symplectic.QuaternionicLowerParameter
import AlgebraicFPP.Symplectic.QuaternionicLowerOccurrence
import AlgebraicFPP.Symplectic.InducingProjection
import AlgebraicFPP.HCTheorem23
import ClassicalFPP.SectionFiveQuaternionicBottomInput

/-! The parameter of the retained factor from a subquotient
of middle-degree cohomological induction on that factor. -/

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

local notation "C₁" => quaternionicContentBottomLayerCartan γ η hγ hη k₀
open Langlands.HarishChandra
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable {X : HC.{0} (quaternionicSymplecticPresentation p q).pair}
  {Y : HC.{0} (quaternionicSymplecticPresentation r t).pair}
  (Z : ABPTV.CorrespondingLeviDatum
    (quaternionicContentBottomLayerCartan α β hα hβ i₀) X
    (originalQuaternionicRowWeight p q α β) (originalQuaternionicContentWeight p q α β))

/-- For the smaller Levi it suffices to find any inducing module
whose induction contains the retained factor and which receives
a nonzero map from the restriction of the original inducing module.
No identification of lowest types or parameters is assumed. -/
theorem recover_lower (d : Fibre.Selection (c) (c₁))
    {flip : Bool} (he : RowAxes flip d.axis)
    {S : Set ℝ} (hS : IsLowerSet S)
    (hsel : ∀ i, (c) i ∈ S ↔ i ∈ Set.range d.axis)
    (hw : ∀ i, Sum.elim γ η i = Sum.elim α β (d.axis i))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra r t))
    (hY : (ABPTV.inCoordinates (quaternionicSymplecticPresentation r t) Y).IsIrreducible)
    (low : (originalQuaternionicCompactWeightData r t).IsLowest
      (ABPTV.inCoordinates (quaternionicSymplecticPresentation r t) Y).coaction δ)
    (hδ : (originalQuaternionicCompactWeightData r t).IsHighestWeight δ
      (originalQuaternionicRowWeight r t γ η))
    (M : Representations.{0} (Q₁).leviPair) (hM : M.IsHarishChandra)
    (hi : M.IsIrreducible) (hs : Representations.IsSubquotient Y.obj
      ((Q₁).rightCohomologicalInduction (Q₁).degree M))
    (g : Z.inducing.V →ₗ[ℂ] M.V) (hn : g ≠ 0)
    (hL : ∀ x v, g (Z.inducing.action (d.inclusion (D) (D₁) x) v) = M.action x (g v))
    {f : CartanData} (hr : ∀ i, ((b).repr (Z.parameter + (Q).rhoU) i).im = 0)
    (rows : f.Rows (c))
    (spec : f.Spectrum (c) (fun i ↦ ((b).repr (Z.parameter + (Q).rhoU) i).re)) :
    HasFineRows γ η hγ hη Y ((f.restrict S).orient flip) := by
  let U := quaternionicContentBottomLayerInput γ η hγ hη k₀ Y δ hY low hδ
  let Z₁ := U.selectedLevi (ABPTV.theorem23 (originalQuaternionicSymplecticCartanPair r t))
  have ho := lower_occurrence α β hα hβ i₀ γ η hγ hη k₀ Z Z₁ d he hS hsel hw M g hn hL
  obtain ⟨g₁,hg₁,hgL⟩ := (C₁).projection_to_inducing U Z₁
    (Z.inducing.action.comp (d.inclusion (D) (D₁))) M hM hi ho hs g hn hL
  exact lower_parameter α β hα hβ i₀ γ η hγ hη k₀ Z Z₁ d he hS hsel g₁ hg₁ hgL hr rows spec

end ClassicalFPP.SectionFive.Contents
