import ClassicalFPP.SectionSevenAlgebraicOrientation

/-! Passing from the positive compact group to its inverse image
in the spin Levi. -/

noncomputable section
open Module Representation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H g V : Type} [Group K] [Group H] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ K V} {τ : Representation ℂ H V}
    {π : g →ₗ⁅ℂ⁆ End ℂ V}

/-- Above each element one lift acts by the prescribed operator
and the other by its negative. -/
structure LiftedAction (ρ : Representation ℂ K V) (τ : Representation ℂ H V) : Prop where
  lifts : ∀ k, ∃ h, τ h = ρ k
  signs : ∀ h, ∃ k, τ h = ρ k ∨ τ h = -ρ k

namespace LiftedAction

variable (L : LiftedAction ρ τ)

def lift (L : LiftedAction ρ τ) (U : Subrepresentation ρ) : Subrepresentation τ where
  toSubmodule := U.toSubmodule
  apply_mem_toSubmodule h v hv := by
    obtain ⟨k, e | e⟩ := L.signs h
    · rw [e]
      exact U.apply_mem_toSubmodule k hv
    rw [e, LinearMap.neg_apply]
    exact U.toSubmodule.neg_mem (U.apply_mem_toSubmodule k hv)

theorem simple {U : Subrepresentation ρ} (hU : SimplePart π U) :
    SimplePart π (L.lift U) := by
  refine ⟨fun h ↦ hU.1 (Subrepresentation.toSubmodule_injective
    (congrArg (Subrepresentation.toSubmodule (ρ := τ)) h)), hU.2.1, ?_⟩
  intro S le stable ne
  let R : Subrepresentation ρ := ⟨S.toSubmodule, by
    intro k v hv
    obtain ⟨h,e⟩ := L.lifts k
    rw [← e]
    exact S.apply_mem_toSubmodule h hv⟩
  have he := hU.2.2 R le stable (fun h ↦ ne (Subrepresentation.toSubmodule_injective
    (congrArg (Subrepresentation.toSubmodule (ρ := ρ)) h)))
  exact Subrepresentation.toSubmodule_injective (congrArg (Subrepresentation.toSubmodule (ρ := ρ)) he)

theorem inequivalent {U W : Subrepresentation ρ}
    (h : ∀ f : U.toRepresentation.IntertwiningMap W.toRepresentation,
      LieCompatible π (U := U) (W := W) f → f = 0)
    (f : (L.lift U).toRepresentation.IntertwiningMap (L.lift W).toRepresentation)
    (hf : LieCompatible π (U := L.lift U) (W := L.lift W) f) : f = 0 := by
  let F : U.toRepresentation.IntertwiningMap W.toRepresentation :=
    ⟨f.toLinearMap, fun k ↦ by
      obtain ⟨a, e⟩ := L.lifts k
      have eU (v : U.toSubmodule) : U.toRepresentation k v =
          (L.lift U).toRepresentation a v := Subtype.ext (LinearMap.congr_fun e.symm _)
      have eW (v : W.toSubmodule) : W.toRepresentation k v =
          (L.lift W).toRepresentation a v := Subtype.ext (LinearMap.congr_fun e.symm _)
      apply LinearMap.ext
      intro v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, eU, eW]
      exact f.isIntertwining _ _ _ _⟩
  have he : F = 0 := h F hf
  ext v
  exact congrArg (fun t : U.toRepresentation.IntertwiningMap W.toRepresentation ↦
    (t v).val) he

end LiftedAction

variable {χ : K →* ℤˣ} {T : Orientation χ ρ}

/-- The irreducible, inequivalent summands persist with the same
underlying subspaces and the same infinitesimal action. -/
theorem Orientation.Splits.spin (S : T.Splits π)
    (L : LiftedAction (ρ.comp χ.ker.subtype) τ) :
    let U := L.lift (T.part 1)
    let W := L.lift (T.part (-1))
    IsCompl U.toSubmodule W.toSubmodule ∧ SimplePart π U ∧ SimplePart π W ∧
    (∀ f : U.toRepresentation.IntertwiningMap W.toRepresentation,
      LieCompatible π (U := U) (W := W) f → f = 0) ∧
    (∀ f : W.toRepresentation.IntertwiningMap U.toRepresentation,
      LieCompatible π (U := W) (W := U) f → f = 0) :=
  ⟨S.complementary, L.simple S.plus, L.simple S.minus,
    L.inequivalent (U := T.part 1) (W := T.part (-1)) S.noForward,
    L.inequivalent (U := T.part (-1)) (W := T.part 1) S.noBackward⟩

end ClassicalFPP.SectionSeven
