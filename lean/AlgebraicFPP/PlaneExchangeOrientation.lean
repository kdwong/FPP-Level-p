import AlgebraicFPP.SelectedInducedOrientation

/-! The orientation of a plane exchange on a selected simple summand. -/
noncomputable section
open Representation Module
set_option autoImplicit false
set_option maxHeartbeats 430000
namespace ClassicalFPP.SectionSeven.Orientation
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K g V W : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
  {π : g →ₗ⁅ℂ⁆ End ℂ V} {δ : g →ₗ⁅ℂ⁆ End ℂ W}
  {χ : K →* ℤˣ}

/-- The evaluation on one nonzero oriented vector suffices to determine
the orientation of the intertwiner, even when the target is reducible. -/
theorem exchange (T : Orientation χ ρ) (S : Orientation χ σ)
    (hT : ∀ X v, T.op (π X v) = π X (T.op v))
    (hS : ∀ X w, S.op (δ X w) = δ X (S.op w))
    (hir : JointlyIrreducible ρ π)
    (F : ρ.IntertwiningMap σ) (hF : ∀ X v, F (π X v) = δ X (F v))
    {u : V} (hu : u ≠ 0) (he : F (T.op u) = S.op (F u)) :
    ∀ v, F (T.op v) = S.op (F v) := by
  let E : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker (F.toLinearMap.comp T.op - S.op.comp F.toLinearMap)
      apply_mem_toSubmodule := by
        intro k v hv
        have e : F (T.op v) = S.op (F v) := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
        apply LinearMap.mem_ker.mpr
        change F (T.op (ρ k v)) - S.op (F (ρ k v)) = 0
        rw [T.twist,map_smul,F.isIntertwining _ _ k _,F.isIntertwining _ _ k v,
          S.twist,e,sub_self] }
  have hn : E ≠ ⊥ := by
    have h : u ∈ E.toSubmodule := LinearMap.mem_ker.mpr (sub_eq_zero.mpr he)
    intro e
    rw [e] at h
    exact hu h
  have ht := (hir.2 E (by
    intro X v hv
    have e : F (T.op v) = S.op (F v) := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
    apply LinearMap.mem_ker.mpr
    change F (T.op (π X v)) - S.op (F (π X v)) = 0
    rw [hT,hF,hF,hS,e,sub_self])).resolve_left hn
  intro v
  have h : v ∈ E.toSubmodule := by rw [ht]; exact Submodule.mem_top
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp h)

/-- A permutation of the planes, together with an even set of orientation
reversals, preserves both parts. No invertibility of the operator is needed. -/
theorem exchange_parts (T : Orientation χ ρ) (S : Orientation χ σ)
    (hT : ∀ X v, T.op (π X v) = π X (T.op v))
    (hS : ∀ X w, S.op (δ X w) = δ X (S.op w))
    (hir : JointlyIrreducible ρ π)
    (F : ρ.IntertwiningMap σ) (hF : ∀ X v, F (π X v) = δ X (F v))
    {ι : Type} [Fintype ι] (s t : ι → ℤˣ) (ht : parity t = 1) (e : Equiv.Perm ι)
    {u : V} (hu : u ≠ 0) (hs : T.op u = signValue (parity s) • u)
    (hp : S.op (F u) = signValue (parity ((s * t) ∘ e)) • F u) :
    ∀ ε : ℂ, ∀ v ∈ (T.part ε).toSubmodule, F v ∈ (S.part ε).toSubmodule := by
  have he := T.exchange S hT hS hir F hF hu (by
    rw [hs,map_smul,hp,parity_preserved s t ht e])
  intro ε v hv
  have hv' : T.op v = ε • v := End.mem_eigenspace_iff.mp hv
  apply End.mem_eigenspace_iff.mpr
  rw [← he,hv',map_smul]

#print axioms exchange_parts
end ClassicalFPP.SectionSeven.Orientation
