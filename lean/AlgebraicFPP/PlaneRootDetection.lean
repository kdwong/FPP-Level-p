import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactChange
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.RationalTangent

/-! Injectivity on a compact type by evaluation in an intermediate Levi. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]


namespace PlaneInduction
open TauCeti.Comodule
variable {W W' : Representations.{0} A₀} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (c : TauCeti.Comodule ℂ A Y) (R : W ⟶ W')

/-- The kernel contains no copy of the prescribed compact representation. -/
def Detects : Prop :=
  letI := c
  letI := W.coaction
  ∀ p : Hom ℂ A Y W.V, (∀ v, linearMap R (p v) = 0) → ∀ v, p v = 0

theorem compact_range
    (p : letI := c; letI := W.coaction; Hom ℂ A Y W.V)
    (Z : g) (hZ : Z ∈ A₀.inclusion.range) :
    letI := c
    letI := W.coaction
    ∀ v ∈ LinearMap.range p.toLinearMap, W.action Z v ∈ LinearMap.range p.toLinearMap := by
  let _ := c
  let _ := W.coaction
  obtain ⟨X,rfl⟩ := hZ
  rintro _ ⟨u,rfl⟩
  refine ⟨coactComponent (tangentFunctional A X) u,?_⟩
  change p (coactComponent (tangentFunctional A X) u) = W.action (A₀.inclusion X) (p u)
  rw [W.differential]
  exact (differential_natural X p u).symm

variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)
local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D

theorem zero_of_fibre (hF : F₀.MeetsCompact)
    (p : letI := c;letI := (J₀).coaction; Hom ℂ A Y (J₀).V)
    (h : letI := c;letI := (J₀).coaction; ∀ v, (ev₀) (p v) = 0) :
    letI := c
    letI := (J₀).coaction
    ∀ v, p v = 0 := by
  let _ := c
  let _ := (J₀).coaction
  suffices he : p = 0 by intro v;rw [he];rfl
  exact SectionFive.normalizedEvaluation_compact_injective F₀ hb χ D hF.1 c p 0
    (fun v ↦ (h v).trans (map_zero (ev₀)).symm)

abbrev restricted : TauCeti.Comodule ℂ B Y :=
  letI := c
  Corestrict F₀.parabolicData.compact.coordinate.toCoalgHom

theorem induced (hF : F₀.MeetsCompact) (hχ : (χ.value:B) = 1)
    {D' : Representations.{0} L₀} (f : D ⟶ D')
    (hf : Detects (restricted c F₀) f) :
    Detects c ((F₀.parameterFunctor χ hb).map f) := by
  let _ := c
  let _ := (J₀).coaction
  let _ := restricted c F₀
  let _ := D.coaction
  intro p hp
  apply zero_of_fibre c F₀ hb χ D hF p
  let q := F₀.parameterEvaluationFixedFibre hb χ D c hχ p
  have hq (v) : q v = (ev₀) (p v) := F₀.parameterEvaluationFixedFibre_apply hb χ D c hχ p v
  have he (v) : linearMap f (q v) = 0 := by
    rw [hq]
    exact (LinearMap.congr_fun (F₀.parameterEvaluation_map hb χ D f) (p v)).symm.trans
      ((congrArg (F₀.parameterEvaluation hb χ D') (hp v)).trans (map_zero _))
  exact fun v ↦ (hq v).symm.trans (hf q he v)

#print axioms induced
end PlaneInduction
end ClassicalFPP.SectionSeven
