import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallValues
import AlgebraicFPP.PlaneRegularOperators

/-! Analytic restriction of rank-one integrals. The comparison is
made along strictly positive parameters only. No projection of the
value of a singular integral onto its putative image is assumed. -/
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
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The ambient operator evaluated on a local compact branch along a
sequence of regular parameters. The target may be the entire local
compact picture. -/
def RestrictionLimit (D : LocalOperator) (u : ℝ) (a : M →ₗ[ℂ] N)
    (b : M →ₗ[ℂ] D.F) (q : N →ₗ[ℂ] D.W) :=
  ∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto (fun n ↦ (z n : ℂ)) atTop (𝓝[≠] (u : ℂ)) ∧
    ∀ v, Tendsto (fun n ↦ D.A (z n) (D.i (b v))) atTop (𝓝 (q (a v)))

theorem ForwardValue.restrict {a : M →ₗ[ℂ] N} {b : M →ₗ[ℂ] D.F} {q : N →ₗ[ℂ] D.W}
    (h : D.ForwardValue u) (hr : D.RestrictionLimit u a b q) :
    ∃ c : N →ₗ[ℂ] D.F, ∀ v, D.Value u (b v) (c (a v)) := by
  obtain ⟨z,_,hz,ht⟩ := hr
  obtain ⟨f,ha,_,_⟩ := h.affine id (z := (u : ℂ)) analyticAt_id rfl
  obtain ⟨p,hp⟩ := D.j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr D.embedding)
  refine ⟨p.comp q,fun v ↦ (ha.value _ _).mpr ?_⟩
  have hl : Tendsto (fun x ↦ D.A x (D.i (b v))) (𝓝[≠] (u : ℂ))
      (𝓝 (f u • D.j (b v))) :=
    ((ha.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul
      tendsto_const_nhds).congr' (ha.2 (b v)).symm
  have e := tendsto_nhds_unique (ht v) (hl.comp hz)
  rw [LinearMap.comp_apply,e,map_smul]
  exact congrArg (fun x ↦ f u • x) (LinearMap.congr_fun hp (b v))

end LocalOperator

namespace SignedOrder

/-- Comparison with local rank-one induction before identifying
the value on the target type. -/
def CompactWallRestrictions (l : Fin r → ℕ) (j : Fin r) {e : Ray → Fin r → ℝ}
    (T : Operators e) : Prop :=
  ∀ t a b (h : Forward (e t) a b), Adjacent a b →
    ∀ p q, Crosses a b p q → ∀ z : T.W a, z ≠ 0 →
      ∃ (D : LocalOperator) (u : ℝ) (f : T.W a →ₗ[ℂ] D.F) (g : T.W b →ₗ[ℂ] D.W),
        PlaneWall l j (e t) p q D u ∧ f z ≠ 0 ∧
          D.RestrictionLimit u (T.operator t a b h) f g

theorem CompactWallRestrictions.factors {e : Ray → Fin r → ℝ} {T : Operators e}
    (p : Planes m l x h) (hw : CompactWallRestrictions l j T) : OnPlaneWalls l j T := by
  intro t a b f adj s v hc
  apply Factors.step
  intro z hz
  obtain ⟨D,u,g,q,hD,hg,hq⟩ := hw t a b f adj s v hc z hz
  obtain ⟨c,he⟩ := (hD.forward p f hc).restrict hq
  exact ⟨D,u,g,c,hD,hg,he⟩

#print axioms CompactWallRestrictions.factors
end SignedOrder
end ClassicalFPP.SectionSeven
