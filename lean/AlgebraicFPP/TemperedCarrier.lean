import SharedGK.Modules.Basic
import AlgebraicFPP.SimpleFactorValue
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
/-- Multiplicity one determines the actual inducing submodule, including
when the inducing representation contains isomorphic direct summands. -/
theorem tempered_projection_unique
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (Z : ClassicalFPP.Representations.{0} L)
    (hm : letI := δ.action
          letI := ((I₀).obj Z).coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ)
            ((I₀).obj Z).V) = 1)
    {U V : ClassicalFPP.Representations.{0} L}
    (i : U ⟶ Z) (p : Z ⟶ U) (hi : i ≫ p = 𝟙 U)
    (j : V ⟶ Z) (hV : V.IsIrreducible)
    (hU₀ : δ.Occurs ((I₀).obj U).coaction)
    (hV₀ : δ.Occurs ((I₀).obj V).coaction) :
    j ≫ p ≫ i = j := by
  letI := δ.action
  letI := ((I₀).obj Z).coaction
  letI := ((I₀).obj U).coaction
  letI := ((I₀).obj V).coaction
  let D := TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) ((I₀).obj Z).V
  letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨a,u,hu⟩ := occurs_in_fibre K T hP χ₀ δ hspan U hU₀
  obtain ⟨b,v,hv⟩ := occurs_in_fibre K T hP χ₀ δ hspan V hV₀
  let a₀ : D := (toComoduleHom (morphism_intertwines ((I₀).map i))).comp a
  let b₀ : D := (toComoduleHom (morphism_intertwines ((I₀).map j))).comp b
  have ha (x) : e₀ Z (a₀ x) = linearMap i (e₀ U (a x)) :=
    LinearMap.congr_fun (T.parameterEvaluation_map hP χ₀ U i) (a x)
  have hb (x) : e₀ Z (b₀ x) = linearMap j (e₀ V (b x)) :=
    LinearMap.congr_fun (T.parameterEvaluation_map hP χ₀ V j) (b x)
  have hpi (y) : linearMap p (linearMap i y) = y :=
    LinearMap.congr_fun (congrArg linearMap hi) y
  have hn : a₀ ≠ 0 := by
    intro he
    apply hu
    rw [← hpi (e₀ U (a u)), ← ha, he, TauCeti.Comodule.Hom.zero_apply,
      map_zero, map_zero]
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' a₀ hn).mp hm b₀
  have ht : linearMap j (e₀ V (b v)) = linearMap i (c • e₀ U (a v)) := by
    rw [map_smul (linearMap i), ← ha, ← hb, ← hc]
    change e₀ Z (c • a₀ v) = _
    rw [map_smul]
  apply hom_eq_of_simple_vector hV _ _ hv
  change linearMap i (linearMap p (linearMap j (e₀ V (b v)))) = _
  rw [ht, hpi]

end ClassicalFPP.SectionThree
