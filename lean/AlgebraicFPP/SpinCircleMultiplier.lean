import AlgebraicFPP.SpinAngularComparison

/-! The normalized rank-one operator on the circle weights zero and two. -/

noncomputable section
open Representation Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.CircleBlock
open Axes SectionThree

/-- The weight $n$ of the rotation circle. -/
def weight (n : ℕ) : Representation ℂ Circle ℂ where
  toFun k := (k : ℂ)^n • LinearMap.id
  map_one' := by
    apply LinearMap.ext
    intro v
    change (↑(1 : Circle) : ℂ)^n * v = v
    simp
  map_mul' k l := by
    apply LinearMap.ext
    intro v
    change ((↑(k*l) : ℂ)^n) * v = (k : ℂ)^n * ((l : ℂ)^n * v)
    rw [Circle.coe_mul,mul_pow,mul_assoc]

theorem simple (n : ℕ) : IsIrreducible (weight n) where
  toNontrivial := ⟨⟨⊥,⊤,fun h ↦ (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤)
    (congrArg Subrepresentation.toSubmodule h)⟩⟩
  eq_bot_or_eq_top S := by
    rcases eq_bot_or_eq_top S.toSubmodule with h | h
    · exact .inl (Subrepresentation.toSubmodule_injective h)
    · exact .inr (Subrepresentation.toSubmodule_injective h)

/-- The multiplier relative to the reflected weight-two line. -/
def ratio (z : ℂ) : ℂ := (z - 1) / (z + 1)

theorem ratio_meromorphic : MeromorphicOn ratio univ :=
  (MeromorphicOn.id.sub (MeromorphicOn.const 1)).div
    (MeromorphicOn.id.add (MeromorphicOn.const 1))

theorem ratio_continuous {r : ℝ} (hr : 0 ≤ r) : ContinuousAt ratio (r : ℂ) := by
  have h : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast (show r + 1 ≠ 0 by linarith)
  exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) h

local notation "T" => ℂ × ℂ

def bottom (n : ℕ) : LocalOperator where
  K := Circle
  F := ℂ
  V := ℂ
  W := ℂ
  δ := weight n
  ω := weight n
  irreducible := simple n
  i := LinearMap.id
  j := LinearMap.id
  embedding := Function.injective_id
  target _ _ := rfl
  A _ := LinearMap.id
  equivariant _ _ _ _ := rfl
  meromorphic v := MeromorphicOn.const v

theorem bottom_normalized (n : ℕ) : (bottom n).Normalized := fun _ _ ↦ rfl

theorem bottom_value (n : ℕ) (r : ℝ) (v : ℂ) : (bottom n).Value r v v := by
  intro y h
  exact tendsto_nhds_unique (tendsto_const_nhds (x := v)) h

def block (z : ℂ) : Module.End ℂ T :=
  (LinearMap.fst ℂ ℂ ℂ).prod (ratio z • LinearMap.snd ℂ ℂ ℂ)

def upper : LocalOperator where
  K := Circle
  F := ℂ
  V := T
  W := T
  δ := weight 2
  ω := (weight 0).prod (weight 2)
  irreducible := simple 2
  i := LinearMap.inr ℂ ℂ ℂ
  j := LinearMap.inr ℂ ℂ ℂ
  embedding := fun _ _ h ↦ congrArg Prod.snd h
  target k v := Prod.ext (map_zero (weight 0 k)).symm rfl
  A := block
  equivariant s _ k v := by
    refine Prod.ext (map_zero (weight 0 k)).symm ?_
    change ratio s * ((k : ℂ)^2 * v) = (k : ℂ)^2 * (ratio s * v)
    exact mul_left_comm _ _ _
  meromorphic v := by
    have he : (fun z ↦ block z (0,v)) = fun z ↦ ratio z • ((0,v) : T) := by
      funext z
      exact Prod.ext (smul_zero _).symm rfl
    change MeromorphicOn (fun z ↦ block z (0,v)) univ
    rw [he]
    exact ratio_meromorphic.smul (MeromorphicOn.const _)

theorem upper_value {r : ℝ} (hr : 0 ≤ r) (v : ℂ) :
    upper.Value r v (ratio r * v) := by
  intro y h
  change Tendsto (fun z ↦ ((0,ratio z * v) : T)) _ _ at h
  have hlim : Tendsto (fun z ↦ ((0,ratio z * v) : T))
      (𝓝[≠] (r : ℂ)) (𝓝 (0,ratio r * v)) :=
    tendsto_const_nhds.prodMk_nhds
      (((ratio_continuous hr).tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
  exact tendsto_nhds_unique hlim h

end ClassicalFPP.SectionSeven.CircleBlock
