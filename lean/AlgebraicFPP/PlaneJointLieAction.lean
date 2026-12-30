import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLimitActions
import AlgebraicFPP.PlaneRootOperators

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour.RealPlane
variable {n : ℕ} {V l : Type} [AddCommGroup V] [Module ℂ V] [LieRing l] [LieAlgebra ℂ l]
  (ρ : l →ₗ⁅ℂ⁆ End ℂ V) (j : Fin n → planeLie →ₗ⁅ℂ⁆ l)
  (hc : ∀ i k, i ≠ k → ∀ Y, ⁅j i planeH,j k Y⁆ = 0)


variable (e : Basis (PlaneSigns n × (Fin n → ℕ)) ℂ V)
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    (he : ∀ u i, axes ρ j i (e u) = frequency d u i • e u)

/-- At a limit plane, evaluation takes values in the remaining tensor factors.
The identities are the normalized split weight one and the trivial action of
the nilradical for the pair of equal real characters of opposite parity. -/
def LimitEvaluation (i : Fin n) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (f : V →ₗ[ℂ] W),
    (∀ u, f (e u) ≠ 0) ∧
    (∀ v, f (ρ (j i (planeE + planeF)) v) = f v) ∧
    (∀ v, f (ρ (j i (planeE - planeF - planeH)) v) = 0)

include hc hd he in
/-- The two weight strings remain separate under each plane Lie algebra,
including the two limits of discrete series. -/
theorem oriented_plane (i : Fin n) (hl : d i = 1 → LimitEvaluation ρ j e i)
    (X : planeLie) (s : PlaneSigns n) (a : Fin n → ℕ) :
    ρ (j i X) (e (s,a)) ∈ Submodule.span ℂ (Set.range fun b ↦ e (s,b)) := by
  let U := Submodule.span ℂ (Set.range fun b ↦ e (s,b))
  have hlim (h : d i = 1) :
      (∀ u, frequency d u i = -1 → ρ (j i planeE) (e u) = 0) ∧
      (∀ u, frequency d u i = 1 → ρ (j i planeF) (e u) = 0) := by
    obtain ⟨W,hW,rW,f,hf,ha,hu⟩ := hl h
    refine limit_no_crossing e hd (axes ρ j) he (step_E ρ j hc i) (step_F ρ j hc i)
      f hf ?_ ?_
    · simpa only [map_add,LinearMap.add_apply] using ha
    · simpa only [axes,map_sub,LinearMap.sub_apply] using hu
  have hE : ρ (j i planeE) (e (s,a)) ∈ U :=
    root_mem e hd (axes ρ j) he (by norm_num : (1 : ℂ)*1 = 1) (step_E ρ j hc i)
      (fun h ↦ (hlim h).1) s a
  have hF : ρ (j i planeF) (e (s,a)) ∈ U :=
    root_mem e hd (axes ρ j) he (by norm_num : (-1 : ℂ)*(-1) = 1) (step_F ρ j hc i)
      (fun h u hu ↦ (hlim h).2 u (by simpa using hu)) s a
  have hH : ρ (j i planeH) (e (s,a)) ∈ U := by
    change axes ρ j i (e (s,a)) ∈ U
    rw [he]
    exact U.smul_mem _ (Submodule.subset_span ⟨a,rfl⟩)
  have hm : X ∈ plane_sl2.toLieSubalgebra ℂ := by rw [plane_sl2_spans]; trivial
  obtain ⟨x,y,z,hx⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hm
  rw [plane_sl2.lie_e_f] at hx
  subst X
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  repeat' first | apply U.add_mem | apply U.smul_mem | assumption

include hc hd he in
/-- The root spaces of the planes and the centralizer of their Cartan
span the Levi Lie algebra. Hence the Levi preserves every orientation. -/
theorem oriented_lie
    (hl : ∀ i, d i = 1 → LimitEvaluation ρ j e i)
    (hspan : ∀ X : l, ∃ u : Fin n → planeLie, ∀ i,
      ⁅j i planeH,X - ∑ k, j k (u k)⁆ = 0)
    (X : l) (s : PlaneSigns n) (a : Fin n → ℕ) :
    ρ X (e (s,a)) ∈ Submodule.span ℂ (Set.range fun b ↦ e (s,b)) := by
  obtain ⟨u,hu⟩ := hspan X
  have hz := commuting_mem e hd (axes ρ j) he (axes_commute ρ j hu) s a
  rw [map_sub,LinearMap.sub_apply] at hz
  have hsum : ρ (∑ k, j k (u k)) (e (s,a)) ∈
      Submodule.span ℂ (Set.range fun b ↦ e (s,b)) := by
    rw [map_sum,LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k _ ↦ oriented_plane ρ j hc e hd he k (hl k) (u k) s a
  simpa only [sub_add_cancel] using Submodule.add_mem _ hz hsum

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
