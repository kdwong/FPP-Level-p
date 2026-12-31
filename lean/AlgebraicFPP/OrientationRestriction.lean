import ClassicalFPP.SectionSevenAlgebraicOrientation

/-! The orientation of a selected summand of a tempered representation. -/
noncomputable section
open Representation Module
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP.SectionSeven.Orientation
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K g V W U : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W} {μ : Representation ℂ K U}
  {π : g →ₗ⁅ℂ⁆ End ℂ V} {δ : g →ₗ⁅ℂ⁆ End ℂ W}
  {χ : K →* ℤˣ}

def conjugate (T : Orientation χ ρ) (L : Orientation χ μ) (f : μ.IntertwiningMap ρ) :
    μ.IntertwiningMap ρ :=
  (T.op.comp (f.toLinearMap.comp L.op)).intertwiningMap_of_isIntertwiningMap μ ρ (by
    intro k u
    simp only [LinearMap.comp_apply,L.twist,map_smul]
    rw [show f.toLinearMap (μ k (L.op u)) = ρ k (f.toLinearMap (L.op u)) from
      f.isIntertwining _ _ k _, T.twist,smul_smul,signValue_square,one_smul])

/-- Suppose the image of the simple summand contains every copy of the
prescribed type, and that the type is invariant under determinant twist.
The ambient orientation then preserves the selected summand. -/
theorem on_summand (T : Orientation χ ρ) (L : Orientation χ μ)
    (comm : ∀ x v, T.op (π x v) = π x (T.op v))
    (i : σ.IntertwiningMap ρ) (q : ρ.IntertwiningMap σ)
    (hi : ∀ x w, i (δ x w) = π x (i w)) (hq : ∀ x v, q (π x v) = δ x (q v))
    (hqi : ∀ w, q (i w) = w) (hir : JointlyIrreducible σ δ)
    (hfix : ∀ f : μ.IntertwiningMap ρ, ∀ u, i (q (f u)) = f u)
    (f : μ.IntertwiningMap ρ) (u : U) (hu : f u ≠ 0) :
    ∃ S : Orientation χ σ, (∀ w, i (S.op w) = T.op (i w)) ∧
      ∀ x w, S.op (δ x w) = δ x (S.op w) := by
  let F := T.op.comp i.toLinearMap
  have hc (k w) : F (σ k w) = signValue (χ k) • ρ k (F w) := by
    change T.op (i (σ k w)) = _
    rw [i.isIntertwining _ _ k w,T.twist]
    rfl
  have hd (x w) : F (δ x w) = π x (F w) := (congrArg T.op (hi x w)).trans (comm x _)
  let E : Subrepresentation σ :=
    { toSubmodule := LinearMap.ker ((i.toLinearMap.comp (q.toLinearMap.comp F)) - F)
      apply_mem_toSubmodule := by
        intro k w hw
        have e : i (q (F w)) = F w := sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
        apply LinearMap.mem_ker.mpr
        change i (q (F (σ k w))) - F (σ k w) = 0
        rw [hc,map_smul,q.isIntertwining _ _ k _,map_smul,i.isIntertwining _ _ k _,e,sub_self] }
  have hn : E ≠ ⊥ := by
    have hF : F (q (f u)) = T.conjugate L f (L.op u) := by
      change T.op (i (q (f u))) = T.op (f (L.op (L.op u)))
      rw [hfix,← End.mul_apply,L.square,End.one_apply]
    have he : q (f u) ∈ E.toSubmodule := by
      apply LinearMap.mem_ker.mpr
      change i (q (F (q (f u)))) - F (q (f u)) = 0
      rw [hF,hfix,sub_self]
    intro e
    rw [e] at he
    exact hu ((hfix f u).symm.trans ((congrArg i (show q (f u) = 0 from he)).trans (map_zero _)))
  have ht := (hir.2 E (by
    intro x w hw
    have e : i (q (F w)) = F w := sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
    apply LinearMap.mem_ker.mpr
    change i (q (F (δ x w))) - F (δ x w) = 0
    rw [hd,hq,hi,e,sub_self])).resolve_left hn
  have hF (w) : i (q (F w)) = T.op (i w) := by
    have hw : w ∈ E.toSubmodule := by rw [ht]; exact Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
  refine ⟨⟨q.toLinearMap.comp F,?_,?_⟩,hF,?_⟩
  · apply LinearMap.ext
    intro w
    change q (T.op (i (q (F w)))) = w
    rw [hF,← End.mul_apply,T.square,End.one_apply,hqi]
  · intro k w
    change q (F (σ k w)) = signValue (χ k) • σ k (q (F w))
    rw [hc,map_smul,q.isIntertwining _ _ k _]
  · intro x w
    change q (F (δ x w)) = δ x (q (F w))
    rw [hd,hq]

end ClassicalFPP.SectionSeven.Orientation
