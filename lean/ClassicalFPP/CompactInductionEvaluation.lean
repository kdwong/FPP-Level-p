import SharedGK.Modules.Basic
import ClassicalFPP.SmoothPartIntertwiner
import ClassicalFPP.RetainedCompactCoinductionNonzero
import ClassicalFPP.RetainedCompactFiniteInvariantInnerProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open Representation MeasureTheory Langlands.RealCoveringGroups
open scoped Manifold ContDiff

namespace ClassicalFPP.CompactSections

local instance evaluationModuleReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X
local instance evaluationScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

variable {C EC HC K EK HK V : Type*}
  [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [CompactSpace C]
  [MeasurableSpace C] [BorelSpace C] [MeasurableMul C]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HC C]
  [Group K] [TopologicalSpace K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K]
  [AddCommGroup V] [Module ℂ V]
  (μ : Measure C) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
  [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
  (i : C →* K) (hi : Continuous i) (q : K → ℝ) (hq : Continuous q)
  (hq₀ : ∀ k, 0 ≤ q k) (hq₁ : q 1 = 1) (hpeak : ∀ c ≠ 1, q (i c) < 1)
  (hqsm : trivialCoinducedScalar (fun k ↦ (q k : ℂ)) ∈
    smoothLocallyFinitePart IK (coind (1 : PUnit.{1} →* K)
      (Representation.trivial ℂ PUnit.{1} ℂ)))
  (ρ : Representation ℂ C V) (hρ : IsSmoothLocallyFinite (I := IC) ρ)

include μ hi hq hq₀ hq₁ hpeak hqsm hρ

/-- Nonzero smooth locally finite coefficients give a nonzero value at the identity. -/
theorem exists_compactInduced_eval_ne_zero (v : V) (hv : v ≠ 0) :
    ∃ f : (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule,
      f.val.val 1 ≠ 0 := by
  obtain ⟨S, hvS, hS, hs⟩ := hρ v
  letI : Module.Finite ℂ S.toSubmodule := hS
  have hs : IsSmoothFiniteRepresentation (I := IC) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
  obtain ⟨p, _⟩ := exists_invariantInnerProduct_of_smoothFinite_compact μ
    S.toRepresentation hS hs
  letI : InnerProductSpace.Core ℂ S.toSubmodule := p
  letI : NormedAddCommGroup S.toSubmodule := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ S.toSubmodule := InnerProductSpace.ofCore inferInstance
  letI : NormedSpace ℝ S.toSubmodule := NormedSpace.restrictScalars ℝ ℂ S.toSubmodule
  have hcont (x : S.toSubmodule) : Continuous (fun c ↦ S.toRepresentation c x) :=
    (contMDiff_linearMap_finite_orbit hS S.toRepresentation hs LinearMap.id x).continuous
  obtain ⟨f, hf⟩ := exists_smoothCompactCoinduced_eval_ne_zero_of_peak μ i hi q hq
    hq₀ hq₁ hpeak hqsm S.toRepresentation hcont ⟨v, hvS⟩
      (fun h ↦ hv (congrArg Subtype.val h))
  let j : S.toRepresentation.IntertwiningMap ρ :=
    ⟨S.toSubmodule.subtype, fun c ↦ by ext x; rfl⟩
  exact ⟨ClassicalFPP.smoothPartIntertwiner IK (coindMap i j) f,
    fun h ↦ hf (Subtype.ext h)⟩

/-- Evaluation is onto for arbitrary smooth locally finite inducing coefficients. -/
theorem compactInduced_evaluation_surjective :
    Function.Surjective (fun f : (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule ↦
      f.val.val 1) := by
  let S := smoothLocallyFinitePart IK (coind i ρ)
  letI : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
  let j : S.toRepresentation.IntertwiningMap (coind i ρ) :=
    ⟨S.toSubmodule.subtype, fun k ↦ by ext f; rfl⟩
  let E := coinducedIntertwiningEquiv i S.toRepresentation ρ j
  letI : IsSemisimpleRepresentation ρ := isSemisimpleRepresentation_of_smoothLocallyFinite ρ hρ
  obtain ⟨T, hT⟩ := exists_isCompl E.range
  have hzero : T = ⊥ := by
    by_contra hn
    obtain ⟨v, hvT, hv⟩ := T.toSubmodule.ne_bot_iff.mp
      (show T.toSubmodule ≠ ⊥ from fun h ↦ hn (Subrepresentation.toSubmodule_injective h))
    let t : T.toRepresentation.IntertwiningMap ρ :=
      ⟨T.toSubmodule.subtype, fun c ↦ by ext x; rfl⟩
    have ht := hρ.of_injective t Subtype.val_injective
    obtain ⟨f, hf⟩ := exists_compactInduced_eval_ne_zero μ i hi q hq hq₀ hq₁ hpeak hqsm
      T.toRepresentation ht ⟨v, hvT⟩ (fun h ↦ hv (congrArg Subtype.val h))
    let F := ClassicalFPP.smoothPartIntertwiner IK (coindMap i t) f
    have hR : (f.val.val 1 : V) ∈ E.range := ⟨F, rfl⟩
    have hmem : (f.val.val 1 : V) ∈ E.range ⊓ T := ⟨hR, (f.val.val 1).property⟩
    rw [hT.inf_eq_bot] at hmem
    exact hf (Subtype.ext ((Submodule.mem_bot ℂ).mp hmem))
  have htop : E.range = ⊤ := by simpa [hzero] using hT.sup_eq_top
  intro v
  have hv : v ∈ E.range := by rw [htop]; exact Submodule.mem_top
  obtain ⟨f, hf⟩ := hv
  exact ⟨f, hf⟩

end ClassicalFPP.CompactSections
