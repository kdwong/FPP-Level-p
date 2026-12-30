import ClassicalFPP.SectionEightTransitions
import ClassicalFPP.Inertia
import Mathlib.Topology.Order.IntermediateValue

/-! Lemma 9.1. The factors interchanging different blocks tend to the
corresponding reflections on the traceless diagonal multiplicity space. -/

noncomputable section
open Filter
open scoped Topology
namespace ClassicalFPP.SectionNine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- One exchange of two exponents in different moving blocks.
The affine parameter is u + t s, where u exceeds the real dimension
of the division algebra and the relative velocity s is positive. -/
structure Exchange (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  R : Module.End ℝ V
  involutive : Function.Involutive R
  d : ℝ
  u : ℝ
  s : ℝ
  nonneg : 0 ≤ d
  beyond : d < u
  speed : 0 < s

namespace Exchange

variable (E : Exchange V)

def factor (t : ℝ) := RankOneTransition.operator E.R E.d (E.u + E.s * t)

omit [FiniteDimensional ℝ V] in
theorem injective {t : ℝ} (ht : 0 ≤ t) : Function.Injective (E.factor t) :=
  RankOneTransition.injective E.involutive E.nonneg
    (E.beyond.trans_le (le_add_of_nonneg_right (mul_nonneg E.speed.le ht)))

theorem limit {f : ℝ → V} {v : V} (hf : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun t ↦ E.factor t (f t)) atTop (𝓝 (E.R v)) := by
  have hu : Tendsto (fun t ↦ E.d + (E.u + E.s * t)) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop ((b - E.d - E.u) / E.s)] with t ht
    linarith [(div_le_iff₀ E.speed).mp ht]
  have he : Tendsto (fun t ↦ E.d / (E.d + (E.u + E.s * t))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu
  have hr := (E.R.continuous_of_finiteDimensional.tendsto v).comp hf
  simpa only [factor, RankOneTransition.operator, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, Function.comp_def, zero_smul, add_zero] using
    hr.add (he.smul (hf.sub hr))

theorem continuous {T : Type*} [TopologicalSpace T] (p : T → ℝ) (hp : Continuous p)
    (hpos : ∀ x, 0 ≤ p x) (f : T → V) (hf : Continuous f) :
    Continuous fun x ↦ E.factor (p x) (f x) := by
  have hD (x : T) : E.d + (E.u + E.s * p x) ≠ 0 := by
    linarith [E.beyond, E.nonneg, mul_nonneg E.speed.le (hpos x)]
  have hr := E.R.continuous_of_finiteDimensional.comp hf
  exact hr.add ((continuous_const.div (continuous_const.add
    (continuous_const.add (continuous_const.mul hp))) hD).smul (hf.sub hr))

end Exchange

/-- The first exchange of the list acts last. -/
def exchanges : List (Exchange V) → ℝ → Module.End ℝ V
  | [], _ => LinearMap.id
  | E :: es, t => (E.factor t).comp (exchanges es t)

def reflections : List (Exchange V) → Module.End ℝ V
  | [] => LinearMap.id
  | E :: es => E.R.comp (reflections es)

omit [FiniteDimensional ℝ V] in
theorem exchanges_injective (es : List (Exchange V)) {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (exchanges es t) := by
  induction es with
  | nil => exact Function.injective_id
  | cons E es ih => exact (E.injective ht).comp ih

theorem exchanges_limit (es : List (Exchange V)) (v : V) :
    Tendsto (fun t ↦ exchanges es t v) atTop (𝓝 (reflections es v)) := by
  induction es with
  | nil => exact tendsto_const_nhds
  | cons E es ih => exact E.limit ih

theorem exchanges_continuous (es : List (Exchange V)) {T : Type*} [TopologicalSpace T]
    (p : T → ℝ) (hp : Continuous p) (hpos : ∀ x, 0 ≤ p x) (f : T → V) (hf : Continuous f) :
    Continuous fun x ↦ exchanges es (p x) (f x) := by
  induction es with
  | nil => exact hf
  | cons E es ih => exact E.continuous p hp hpos _ ih

end ClassicalFPP.SectionNine
