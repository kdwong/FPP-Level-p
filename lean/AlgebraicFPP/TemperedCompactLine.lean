import SharedGK.Modules.Basic
import AlgebraicFPP.OppositeCompactFibre
import ClassicalFPP.RationalCompactMultiplicityPositive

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
/-- Every occurring compact type is visible in the inducing fibre. -/
theorem occurs_in_fibre
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (Z : ClassicalFPP.Representations.{0} L)
    (ho : δ.Occurs ((I₀).obj Z).coaction) :
    letI := δ.action
    letI := ((I₀).obj Z).coaction
    ∃ a : TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) ((I₀).obj Z).V,
      ∃ v, e₀ Z (a v) ≠ 0 := by
  letI := δ.action
  letI := ((I₀).obj Z).coaction
  obtain ⟨a,ha⟩ := ho
  refine ⟨a,?_⟩
  by_contra! h
  apply ha
  apply LinearMap.ext
  intro u
  apply T.parameterEvaluation_separating_compact_translates hP Z hspan
    K.complexPoints K.separating χ₀
  intro k
  exact (congrArg (e₀ Z) (atPoint_natural (K.complexPoints k).ofConv
    a.toLinearMap a.map_coact u)).trans (h _)

theorem occurs_of_single_copy
    (Z : ClassicalFPP.Representations.{0} L)
    (hm : letI := δ.action
          letI := ((I₀).obj Z).coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ)
            ((I₀).obj Z).V) = 1) :
    δ.Occurs ((I₀).obj Z).coaction := by
  letI := δ.action
  letI := ((I₀).obj Z).coaction
  let D := TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) ((I₀).obj Z).V
  letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℂ
  have hn : 0 < Module.finrank ℂ D := by rw [show Module.finrank ℂ D = 1 from hm]; exact Nat.zero_lt_one
  letI : Nontrivial D := Module.nontrivial_of_finrank_pos hn
  obtain ⟨a,ha⟩ := exists_ne (0 : D)
  exact ⟨a, fun h ↦ ha (TauCeti.Comodule.Hom.toLinearMap_injective h)⟩

end ClassicalFPP.SectionThree
