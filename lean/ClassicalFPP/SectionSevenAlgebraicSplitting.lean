import ClassicalFPP.SectionSevenAlgebraicAction

/-! Clifford theory of index two for algebraic Harish--Chandra
modules. A constituent is tested against both actions. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V K : Type} [LieRing g] [LieAlgebra ℂ g] [Group K]
    [AddCommGroup V] [Module ℂ V] {χ : K →* ℤˣ} {r : K}
    {ρ : Representation ℂ K V} {π : g →ₗ⁅ℂ⁆ End ℂ V}

/-- Stability under the infinitesimal action. -/
def LieStable (π : g →ₗ⁅ℂ⁆ End ℂ V) (U : Submodule ℂ V) : Prop :=
  ∀ X v, v ∈ U → π X v ∈ U

/-- Irreducibility of a compact subrepresentation as a module for
the Lie algebra and the compact group together. -/
def SimplePart (π : g →ₗ⁅ℂ⁆ End ℂ V) (U : Subrepresentation ρ) : Prop :=
  U ≠ ⊥ ∧ LieStable π U.toSubmodule ∧
    ∀ S ≤ U, LieStable π S.toSubmodule → S ≠ ⊥ → S = U

/-- A compact intertwiner commutes with the Lie algebra on its
domain of definition. -/
def LieCompatible (π : g →ₗ⁅ℂ⁆ End ℂ V) {U W : Subrepresentation ρ}
    (f : U.toRepresentation.IntertwiningMap W.toRepresentation) : Prop :=
  ∀ X (u v : U.toSubmodule), π X u.val = v.val → π X (f u).val = (f v).val

namespace Reflection

variable (R : Reflection χ r) (ir : JointlyIrreducible ρ π)
    (cov : ∀ X, ∃ Y, ∀ v, π X (ρ r v) = ρ r (π Y v))
    {U W : Subrepresentation (ρ.comp χ.ker.subtype)}

include R ir cov in
theorem joint_span (S : Subrepresentation (ρ.comp χ.ker.subtype))
    (hs : LieStable π S.toSubmodule) (hn : S ≠ ⊥) :
    S.toSubmodule ⊔ S.toSubmodule.map (ρ r) = ⊤ := by
  obtain ⟨B, hb⟩ := R.orbit S
  have hB : LieStable π B.toSubmodule := by
    rw [hb]
    intro X v hv
    obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨Y, hY⟩ := cov X
    rw [map_add, hY]
    exact Submodule.mem_sup.mpr ⟨_, hs X _ hx, _, ⟨_, hs Y _ hy, rfl⟩, rfl⟩
  rcases ir.2 B hB with he | he
  · have ht : S.toSubmodule ⊔ S.toSubmodule.map (ρ r) = ⊥ :=
      hb.symm.trans (congrArg Subrepresentation.toSubmodule he)
    exact (hn (Subrepresentation.toSubmodule_injective
      (eq_bot_iff.mpr (le_sup_left.trans_eq ht)))).elim
  exact hb.symm.trans (congrArg Subrepresentation.toSubmodule he)

include R ir cov in
theorem joint_simple (hs : LieStable π U.toSubmodule) (hn : U ≠ ⊥)
    (dis : Disjoint U.toSubmodule W.toSubmodule)
    (swap : ∀ v ∈ U.toSubmodule, ρ r v ∈ W.toSubmodule) :
    SimplePart π U := by
  refine ⟨hn, hs, ?_⟩
  intro S le hS ne
  refine le.antisymm ?_
  intro u hu
  have ht := R.joint_span ir cov S hS ne
  have h : u ∈ S.toSubmodule ⊔ S.toSubmodule.map (ρ r) := by rw [ht]; exact Submodule.mem_top
  obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
  have hu' : ρ r y ∈ U.toSubmodule := by
    simpa only [add_sub_cancel_left] using U.toSubmodule.sub_mem hu (le hx)
  have hz := Submodule.disjoint_def.mp dis _ hu' (swap _ (le hy))
  rwa [hz, add_zero]

include R cov in
theorem joint_inequivalent (sc : ScalarEndomorphisms ρ π)
    (hc : IsCompl U.toSubmodule W.toSubmodule)
    (hU : LieStable π U.toSubmodule) (hW : LieStable π W.toSubmodule)
    (swap : ∀ v ∈ U.toSubmodule, ρ r v ∈ W.toSubmodule)
    (f : U.toRepresentation.IntertwiningMap W.toRepresentation)
    (hf : LieCompatible π (U := U) (W := W) f) : f = 0 := by
  obtain ⟨F, left, right, equiv⟩ := extension hc f
  have he (X) (v) : F (π X v) = π X (F v) := by
    obtain ⟨u, w, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl hc v
    let u' : U.toSubmodule := ⟨_, hU X _ u.property⟩
    have eq : F (π X u.val) = π X (F u.val) := by
      rw [left u, hf X u u' rfl]
      exact left u'
    rw [map_add, map_add, eq, right _ (hW X _ w.property), map_add F,
      right _ w.property, add_zero, add_zero]
  have hcomm (X) (v) : symmetrize ρ r F (π X v) = π X (symmetrize ρ r F v) := by
    obtain ⟨Y, hY⟩ := cov X
    have flip : ρ r (π X v) = π Y (ρ r v) := by
      have h := congrArg (ρ r) (hY (ρ r v))
      rwa [R.twice, R.twice] at h
    simp only [symmetrize, LinearMap.add_apply, LinearMap.comp_apply, map_add, flip, he, hY]
  obtain ⟨a, ha⟩ := sc _ (R.symmetrize_commutes F equiv) hcomm
  ext u
  have eq : F u.val + ρ r (F (ρ r u.val)) = a • u.val := ha u.val
  rw [left, right _ (swap _ u.property), map_zero, add_zero] at eq
  have hm : (f u).val ∈ U.toSubmodule := eq.symm ▸ U.toSubmodule.smul_mem _ u.property
  exact Submodule.disjoint_def.mp hc.disjoint _ hm (f u).property

end Reflection
end ClassicalFPP.SectionSeven
