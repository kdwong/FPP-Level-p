import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDeformationWalls

/-! Absence of poles on the entire forward half-line, including the
fixed factors, and the precise possible zeros. -/
noncomputable section
open Representation Langlands.RealCoveringGroups Set Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
variable {r m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h v u : ℝ}
    {j i k : Fin r} {D : LocalOperator}

namespace LocalOperator

/-- The analytic scalar of the continued operator on one compact type.
There is no nonvanishing requirement. -/
def AnalyticScalar (D : LocalOperator) (u : ℝ) (f : ℂ → ℂ) :=
  AnalyticAt ℂ f (u : ℂ) ∧ ∀ v, (fun z ↦ D.A z (D.i v)) =ᶠ[𝓝[≠] (u : ℂ)]
    fun z ↦ f z • D.j v

theorem AnalyticScalar.value {f : ℂ → ℂ} (a : D.AnalyticScalar u f)
    (z w : D.F) : D.Value u z w ↔ w = f u • z := by
  have hlim : Tendsto (fun x ↦ D.A x (D.i z)) (𝓝[≠] (u : ℂ)) (𝓝 (f u • D.j z)) :=
    ((a.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul
      tendsto_const_nhds).congr' (a.2 z).symm
  constructor
  · intro hv
    apply D.embedding
    rw [map_smul]
    exact hv _ hlim
  rintro rfl b hb
  rw [map_smul]
  exact tendsto_nhds_unique hlim hb

theorem Normalized.analytic (n : D.Normalized) (u : ℝ) : D.AnalyticScalar u (fun _ ↦ 1) :=
  ⟨analyticAt_const,fun v ↦ by simpa only [one_smul] using n.lowest.continuation v (u : ℂ)⟩

def ratio (c : ℝ) (z : ℂ) := (z - c) / (z + c)

theorem Transition.analytic {c : ℝ} (h : D.Transition c) (hc : 0 < c) (hu : 0 ≤ u) :
    D.AnalyticScalar u (ratio c) := by
  have hd : (u : ℂ) + c ≠ 0 := by exact_mod_cast (show u+c ≠ 0 by linarith)
  refine ⟨(analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) hd,
    fun v ↦ ?_⟩
  exact (compact_transition_meromorphic D.A D.i D.j LinearMap.id Function.surjective_id c
    D.meromorphic h.on_type v).1 _

theorem ratio_zero_iff {c : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    ratio c u = 0 ↔ u = c := by
  have hd : (u : ℂ) + c ≠ 0 := by exact_mod_cast (show u+c ≠ 0 by linarith)
  simp only [ratio,div_eq_zero_iff,hd,or_false,sub_eq_zero,Complex.ofReal_inj]

theorem ratio_origin {c : ℝ} (hc : 0 < c) : ratio c 0 = -1 := by
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  simp [ratio,neg_div,div_self hn]

end LocalOperator

open LocalOperator

theorem ExchangeBranch.analytic {a b : ℤ} (p : Planes m l x h)
    (e : ExchangeBranch l j i k D a b) (hu : 0 ≤ u) :
    D.AnalyticScalar u (fun _ ↦ 1) ∨
    (l i ≤ l j ∧ 0 < ((l i : ℝ) - l k + 2) / 2 ∧
      D.AnalyticScalar u (ratio (((l i : ℝ) - l k + 2) / 2))) := by
  rcases e.occurs with ho|ho
  · exact .inl ((e.lowest (ho.source p)).analytic u)
  rcases ho.target p with h₀|⟨h₁,h₂⟩
  · exact .inl ((e.lowest h₀).analytic u)
  have hl : (l k : ℝ) ≤ l i := by exact_mod_cast ho.ordered
  have hc : 0 < ((l i : ℝ) - l k + 2) / 2 := by linarith
  obtain ⟨E⟩ := e.next h₁
  exact .inr ⟨h₂,hc,(E.transition (p.degrees k).1).analytic hc hu⟩

theorem EndBranch.analytic {w : ℤ} (p : Planes m l x h)
    (e : EndBranch l j i D w) (hu : 0 ≤ u) :
    D.AnalyticScalar u (fun _ ↦ 1) ∨
    (l i ≤ l j ∧ 0 < (l i : ℝ) / 2 ∧ D.AnalyticScalar u (ratio ((l i : ℝ) / 2))) := by
  rcases e.occurs with ho|ho
  · exact .inl ((e.lowest (ho.source p)).analytic u)
  rcases ho.target p with h₀|⟨h₁,h₂⟩
  · exact .inl ((e.lowest h₀).analytic u)
  have hl : 2 ≤ (l i : ℝ) := by exact_mod_cast (p.degrees i).1
  have hc : 0 < (l i : ℝ) / 2 := by linarith
  obtain ⟨E⟩ := e.next h₁
  exact .inr ⟨h₂,hc,E.transition.analytic hc hu⟩

#print axioms ExchangeBranch.analytic
#print axioms EndBranch.analytic
end ClassicalFPP.SectionSeven
