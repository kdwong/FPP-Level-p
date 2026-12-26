import ClassicalFPP.SectionSevenLowest

/-! Regular restriction of a normalized operator to a contributing
compact type. It suffices to compare the two projected differentials
on one nonzero vector of that irreducible type. -/

noncomputable section
open Representation Langlands.RealCoveringGroups Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionSeven

/-- The operator between two compact realizations, restricted to a
fixed pair of embeddings of an irreducible compact type. -/
structure LocalOperator where
  K : Type
  [groupK : Group K]
  F : Type
  [addF : AddCommGroup F]
  [moduleF : Module ℂ F]
  V : Type
  [normV : NormedAddCommGroup V]
  [spaceV : NormedSpace ℂ V]
  W : Type
  [normW : NormedAddCommGroup W]
  [spaceW : NormedSpace ℂ W]
  δ : Representation ℂ K F
  ω : Representation ℂ K W
  [irreducible : IsIrreducible δ]
  i : F →ₗ[ℂ] V
  j : F →ₗ[ℂ] W
  embedding : Function.Injective j
  target : ∀ k v, j (δ k v) = ω k (j v)
  A : ℂ → V →ₗ[ℂ] W
  equivariant : ∀ s : ℝ, 0 < s → ∀ k v, A s (i (δ k v)) = ω k (A s (i v))
  meromorphic : ∀ v, MeromorphicOn (fun z ↦ A z (i v)) univ

attribute [instance] LocalOperator.groupK LocalOperator.addF LocalOperator.moduleF
  LocalOperator.normV LocalOperator.spaceV LocalOperator.normW LocalOperator.spaceW
  LocalOperator.irreducible

namespace LocalOperator
variable (D : LocalOperator)

/-- Normalization of the lowest local type at positive parameters. -/
def Normalized : Prop := ∀ s : ℝ, 0 < s → (D.A s).comp D.i = D.j

/-- The projected intertwining identity before cancellation of either factor. -/
def Transition (κ : ℝ) : Prop :=
  ∃ v : D.F, v ≠ 0 ∧ ∀ s : ℝ, 0 < s →
    D.A s (D.i (((s+κ : ℝ) : ℂ) • v)) = D.j (((s-κ : ℝ) : ℂ) • v)

/-- The restriction admits an analytic continuation with a nonzero
scalar on this compact type. The unreduced operator may have a pole
on a different type at the same parameter. -/
def Regular (u : ℝ) : Prop :=
  ∃ a : ℂ → ℂ, AnalyticAt ℂ a (u : ℂ) ∧ a u ≠ 0 ∧
    ∀ v, (fun z ↦ D.A z (D.i v)) =ᶠ[𝓝[≠] (u : ℂ)] fun z ↦ a z • D.j v

variable {D} {κ u : ℝ}

theorem Normalized.lowest (h : D.Normalized) : Lowest D.A D.i D.j :=
  ⟨D.meromorphic, h⟩

theorem Normalized.regular (h : D.Normalized) (u : ℝ) : D.Regular u :=
  ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, fun v ↦ by
    simpa only [one_smul] using h.lowest.continuation v (u : ℂ)⟩

theorem Transition.on_type (h : D.Transition κ) (s : ℝ) (hs : 0 < s) :
    (D.A s).comp (((s+κ : ℝ) : ℂ) • D.i.comp LinearMap.id) =
      ((s-κ : ℝ) : ℂ) • D.j.comp LinearMap.id := by
  let P := (D.A s).comp (((s+κ : ℝ) : ℂ) • D.i.comp LinearMap.id)
  let Q := ((s-κ : ℝ) : ℂ) • D.j.comp LinearMap.id
  let T : IntertwiningMap D.δ D.ω :=
    ⟨P - Q, fun k ↦ LinearMap.ext fun w ↦ by
      change (P-Q) (D.δ k w) = D.ω k ((P-Q) w)
      simp only [P,Q,LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_smul, map_sub, D.equivariant s hs, D.target]⟩
  obtain ⟨v,hv,eq⟩ := h
  have hz : T v = 0 := by
    change P v - Q v = 0
    simpa only [sub_eq_zero, P,Q,LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul] using eq s hs
  have ht : T = 0 := (IsIrreducible.injective_or_eq_zero T).resolve_left
    (fun hi ↦ hv (hi (hz.trans (map_zero T).symm)))
  exact sub_eq_zero.mp (show P-Q = 0 from congrArg IntertwiningMap.toLinearMap ht)

theorem Transition.regular (h : D.Transition κ) (hk : 0 ≤ κ) (hu : κ < u) : D.Regular u := by
  have hd : (u : ℂ) + κ ≠ 0 := by exact_mod_cast (show u+κ ≠ 0 by linarith)
  have hn : (u : ℂ) - κ ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hu.ne')
  refine ⟨fun z ↦ (z - κ) / (z + κ),
    (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) hd,
    div_ne_zero hn hd, fun v ↦ ?_⟩
  exact (compact_transition_meromorphic D.A D.i D.j LinearMap.id Function.surjective_id κ
    D.meromorphic h.on_type v).1 _

/-- A coordinate in the operator obtained by meromorphic continuation.
This condition specifies its value whenever the restricted limit exists. -/
def Value (u : ℝ) (v w : D.F) : Prop :=
  ∀ y, Tendsto (fun z ↦ D.A z (D.i v)) (𝓝[≠] (u : ℂ)) (𝓝 y) → D.j w = y

theorem Regular.scalar (h : D.Regular u) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v w, D.Value u v w → w = a • v := by
  obtain ⟨f,hf,hne,eq⟩ := h
  refine ⟨f u,hne,fun v w hw ↦ D.embedding ?_⟩
  rw [map_smul]
  apply hw
  exact ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul
    tendsto_const_nhds).congr' (eq v).symm

theorem Regular.nonzero (h : D.Regular u) {v w : D.F} (hp : D.Value u v w)
    (hv : v ≠ 0) : w ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h.scalar
  rw [he v w hp]
  exact smul_ne_zero ha hv

theorem Normalized.value (h : D.Normalized) {v w : D.F} (hv : D.Value u v w) : w = v :=
  D.embedding (hv _ (h.lowest.limit v (u : ℂ)))

end LocalOperator
end ClassicalFPP.SectionSeven
