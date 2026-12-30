import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.InducedSelection
import AlgebraicFPP.TemperedCompactLine
import ClassicalFPP.OrdinaryInductionEvaluation

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀


variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [L.Presentation]
    (K : CompactRealization A₀) (T : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "par" => T.parabolicData.parabolic
open CategoryTheory.Limits

open ClassicalFPP.Representations

variable (χ₀ : PairCharacter T.parabolicData.parabolicPair)
    (δ : CompactType A₀)
local notation "I₀" => T.parameterFunctor χ₀ hP
local notation "e₀" => T.parameterEvaluation hP χ₀

include K in
/-- A compact type in an induction from a locally finite sum already
occurs on induction from a simple direct summand. -/
theorem select_tempered_summand
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (Z : ClassicalFPP.Representations.{0} L) (hZ : Z.LocallyFiniteSum)
    (ho : δ.Occurs ((I₀).obj Z).coaction) :
    ∃ (U : ClassicalFPP.Representations.{0} L) (i : U ⟶ Z) (p : Z ⟶ U),
      U.IsIrreducible ∧ i ≫ p = 𝟙 U ∧ δ.Occurs ((I₀).obj U).coaction := by
  letI := δ.action
  letI := ((I₀).obj Z).coaction
  obtain ⟨a,v,hv⟩ := occurs_in_fibre K T hP χ₀ δ hspan Z ho
  obtain ⟨U,i,p,hs,hi,hne⟩ := hZ.select_induced (I₀)
    (Iso.refl ((I₀).obj Z)) (e₀)
    (fun q ↦ T.parameterEvaluation_map hP χ₀ Z q) a.toLinearMap
    (fun h ↦ hv (LinearMap.congr_fun h v))
  letI := ((I₀).obj U).coaction
  exact ⟨U,i,p,hs,hi, (toComoduleHom (morphism_intertwines
    ((Iso.refl ((I₀).obj Z)).hom ≫ (I₀).map p))).comp a, hne⟩

end ClassicalFPP.SectionThree
