import AlgebraicFPP.TriangularSubspace

/-! Strict lowering and a subspace stable under the opposite Borel. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.HighestVector

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]


def below (H : L) (r₀ : ℂ) : Submodule ℂ V :=
  ⨆ t ∈ {z : ℂ | z.re < r₀.re}, (toEnd ℂ L V H).eigenspace t

theorem eigen_bracket (H X : L) (w : V) (s t : ℂ)
    (hx : ⁅H,X⁆ = s • X) (hw : ⁅H,w⁆ = t • w) :
    ⁅H,⁅X,w⁆⁆ = (s + t) • ⁅X,w⁆ := by
  rw [leibniz_lie,hx,hw,smul_lie,lie_smul,add_smul]

theorem lower (H X : L) (w : V) (s t r₀ : ℂ)
    (hx : ⁅H,X⁆ = s • X) (hw : ⁅H,w⁆ = t • w)
    (hs : s.re < 0) (ht : t.re ≤ r₀.re) : ⁅X,w⁆ ∈ below H r₀ := by
  have h : s + t ∈ {z : ℂ | z.re < r₀.re} := by
    change (s + t).re < r₀.re
    rw [Complex.add_re]
    exact (add_lt_of_neg_left t.re hs).trans_le ht
  exact Submodule.mem_iSup_of_mem (s + t) (Submodule.mem_iSup_of_mem h
    (Module.End.mem_eigenspace_iff.mpr (eigen_bracket H X w s t hx hw)))

theorem below_stable (H : L) (r₀ : ℂ) (X : L) (hx : X ∈ below H 0)
    (w : V) (hw : w ∈ below H r₀) : ⁅X,w⁆ ∈ below H r₀ := by
  let W : Submodule ℂ V := below H r₀
  let E : L →ₗ[ℂ] V :=
    { toFun := fun Y ↦ ⁅Y,w⁆
      map_add' := fun _ _ ↦ add_lie _ _ _
      map_smul' := fun _ _ ↦ smul_lie _ _ _ }
  suffices below (V := L) H 0 ≤ W.comap E from this hx
  refine iSup₂_le fun s hs Y hy ↦ ?_
  change s.re < (0 : ℂ).re at hs
  suffices W ≤ W.comap (toEnd ℂ L V Y) from this hw
  refine iSup₂_le fun t ht v hv ↦ ?_
  exact lower H Y v s t r₀ (Module.End.mem_eigenspace_iff.mp hy)
    (Module.End.mem_eigenspace_iff.mp hv) hs (le_of_lt ht)

/-- An irreducible module contains no nonzero Borel-stable subspace
entirely below a specified eigenvalue when the complementary algebra
strictly lowers the grading. -/
theorem lower_stable_eq_bot [LieModule.IsIrreducible ℂ L V]
    (H : L) (n b : LieSubalgebra ℂ L) (hs : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (hn : n.toSubmodule ≤ below H 0) (r₀ : ℂ) (v : V) (hv : v ≠ 0)
    (he : ⁅H,v⁆ = r₀ • v)
    (S : Submodule ℂ V) (hS : S ≤ below H r₀)
    (hb : ∀ Y ∈ b, ∀ w ∈ S, ⁅Y,w⁆ ∈ S) : S = ⊥ := by
  by_contra hne
  let W : LieSubmodule ℂ n V :=
    { below (V := V) H r₀ with
      lie_mem := fun {X w} hw ↦ below_stable H r₀ X (hn X.property) w hw }
  have hl : (LieSubmodule.lieSpan ℂ n (S : Set V)).toSubmodule ≤ W.toSubmodule :=
    show LieSubmodule.lieSpan ℂ n (S : Set V) ≤ W from LieSubmodule.lieSpan_le.mpr
      (fun _ hw ↦ hS hw)
  rw [generate n b hs S hne hb] at hl
  have hd : Disjoint ((toEnd ℂ L V H).eigenspace r₀) (below H r₀) :=
    (toEnd ℂ L V H).eigenspaces_iSupIndep.disjoint_biSup (by simp)
  exact hv (Submodule.disjoint_def.mp hd v (Module.End.mem_eigenspace_iff.mpr he)
    (hl Submodule.mem_top))

end ClassicalFPP.HighestVector
