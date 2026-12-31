import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourStagedEvaluation
import ClassicalFPP.OrdinaryCompactReciprocity

/-! Naturality of the evaluation-preserving isomorphism for induction in stages. -/

noncomputable section

set_option quotPrecheck false

open CategoryTheory WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Representations
attribute [local irreducible] NormalizedData.parameterFunctor NormalizedData.parameterEvaluation

variable {A B C g h l : Type}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (O : NormalizedData P Q) (M : NormalizedData Q L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (χ : PairCharacter O.parabolicData.parabolicPair)
  (ξ : PairCharacter M.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "T" => (M.parameterFunctor ξ hQ).obj Z
local notation "S" => (O.parameterFunctor χ hP).obj (T)
local notation "e₁" => M.parameterEvaluation hQ ξ Z
local notation "e₂" => O.parameterEvaluation hP χ (T)
local notation "pO" => O.parabolicData.parabolic
local notation "pM" => M.parabolicData.parabolic

variable (N : NormalizedData P L) (ν : PairCharacter N.parabolicData.parabolicPair)

local notation "pN" => N.parabolicData.parabolic
local notation "S₀" => (N.parameterFunctor ν hP).obj Z
local notation "e₀" => N.parameterEvaluation hP ν Z
local notation "rO" => O.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "rM" => M.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "rN" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation:arg "dO" x:arg => O.halfDensity.differential x + χ.differential x
local notation:arg "dM" x:arg => M.halfDensity.differential x + ξ.differential x
local notation:arg "dN" x:arg => N.halfDensity.differential x + ν.differential x


variable {Z' : Representations.{0} L}
local notation "T'" => (M.parameterFunctor ξ hQ).obj Z'
local notation "S'" => (O.parameterFunctor χ hP).obj (T')
local notation "e₁'" => M.parameterEvaluation hQ ξ Z'
local notation "e₂'" => O.parameterEvaluation hP χ (T')
local notation "e₀'" => N.parameterEvaluation hP ν Z'
local notation "S₀'" => (N.parameterFunctor ν hP).obj Z'

/-- No compatibility between choices of stage isomorphisms is needed. -/
theorem staged_naturality (i : Z ⟶ Z')
    (e : S₀ ≅ S) (e' : S₀' ≅ S')
    (h : ((e₁).comp (e₂)).comp (linearMap e.hom) = e₀)
    (h' : ((e₁').comp (e₂')).comp (linearMap e'.hom) = e₀') :
    e.hom ≫ (O.parameterFunctor χ hP).map ((M.parameterFunctor ξ hQ).map i) =
      (N.parameterFunctor ν hP).map i ≫ e'.hom := by
  apply (cancel_mono e'.inv).mp
  rw [Category.assoc,Category.assoc,e'.hom_inv_id,Category.comp_id]
  apply N.parameterEvaluation_intertwiner_eq_map hP ν Z i
  have he : (e₀').comp (linearMap e'.inv) = (e₁').comp (e₂') := by
    rw [← h',LinearMap.comp_assoc,← linearMap_comp,e'.inv_hom_id,linearMap_id,LinearMap.comp_id]
  have hh : ((e₁').comp (e₂')).comp
      (linearMap ((O.parameterFunctor χ hP).map ((M.parameterFunctor ξ hQ).map i))) =
      (linearMap i).comp ((e₁).comp (e₂)) := by
    rw [LinearMap.comp_assoc,O.parameterEvaluation_map,← LinearMap.comp_assoc,
      M.parameterEvaluation_map,LinearMap.comp_assoc]
  rw [linearMap_comp,linearMap_comp,← LinearMap.comp_assoc,← LinearMap.comp_assoc,he,
    hh,LinearMap.comp_assoc,h]

#print axioms staged_naturality
end ClassicalFPP.OrdinaryInduction.NormalizedData
