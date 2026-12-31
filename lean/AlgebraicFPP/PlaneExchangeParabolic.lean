import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRootEvaluation
import AlgebraicFPP.PlaneExchangeRadical
import AlgebraicFPP.PlaneExchangeKernel

/-! The exchange evaluation on a normalized ordinary module. -/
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
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneExchange
open PlaneInduction
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)
    (H : F₀.parabolicData.parabolic)
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D

variable (j : Mat →ₗ⁅ℂ⁆ g) (σ u : ℂ)
    (he : H.val = j (σ • M))
    (h : F₀.parabolicData.parabolic = nonnegativeAdjointSubalgebra H.val)

include hr he in
theorem off_diagonal (p q : Mat) (c : ℂ)
    (ha : ⁅σ • M,p - c • q⁆ = (2:ℂ) • (p - c • q)) (v : (J₀).V) :
    ev₀ ((J₀).action (j p) v) = c • ev₀ ((J₀).action (j q) v) := by
  have hX : ⁅H.val,j (p - c • q)⁆ = (2:ℂ) • j (p - c • q) := by
    rw [he,← LieHom.map_lie,ha,map_smul]
  have hz := PlaneInduction.positive F₀ hb χ D H hr _ 2 (by norm_num) hX v
  rw [map_sub,map_smul,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    map_sub,map_smul,sub_eq_zero] at hz
  exact hz

include h he in
theorem diagonal_block (q : Mat) (hq : ⁅M,q⁆ = 0) (v : (J₀).V)
    (hv : ev₀ v = 0) : ev₀ ((J₀).action (j q) v) = 0 := by
  apply preserve F₀ hb χ D H h _ _ v hv
  rw [he,← LieHom.map_lie,smul_lie,hq,smul_zero,map_zero]

include hr h he in
theorem exchange_evaluation (hσ : σ = 1 ∨ σ = -1)
    (hc : ∀ x ∈ positiveAdjointSpace H.val, ⁅H.val,x⁆ = (2:ℂ) • x)
    (hn : finrank ℂ F₀.parabolicData.radical.V = 4)
    (hD : D.action (F₀.parabolicData.projection H) = 0)
    (hχ : χ.differential H = 2*u) :
    Evaluation ((J₀).action.comp j) (ev₀) σ u := by
  have hp := off_diagonal F₀ hb χ D H hr j σ he
  have hz := diagonal_block F₀ hb χ D H j σ he h
  refine ⟨by rcases hσ with rfl|rfl <;> norm_num,
    hp P V σ (upperP σ hσ),?_,hp R U (-σ) (upperR σ hσ),hp N X (-σ) (upperN σ hσ),
    hz Q brMQ,hz Z brMZ⟩
  have hd : F₀.halfDensity.differential H = 4 := by
    rw [density F₀ H 2 (hr.symm ▸ hc),hn]
    norm_num
  intro v
  have heq := F₀.parameterEvaluation_action hb χ D H v
  rw [hd,hχ,hD,LinearMap.zero_apply,zero_add,add_comm,he,map_smul,map_smul,LinearMap.smul_apply,
    map_smul] at heq
  change ev₀ ((J₀).action (j M) v) = _
  rw [mul_smul,←heq,← mul_smul,show σ * σ = 1 from by rcases hσ with rfl|rfl <;> norm_num,one_smul]

#print axioms exchange_evaluation
end PlaneExchange
end ClassicalFPP.SectionSeven
