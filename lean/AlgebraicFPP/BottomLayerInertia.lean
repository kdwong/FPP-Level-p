import AlgebraicFPP.FamilyInertia
import AlgebraicFPP.CopiesInIsotypic

/-! Equation (1) on the actual intersection with a compact layer. -/

noncomputable section

open Representation Module Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {G U X : Type} [Group G] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ U]
  {τ : Representation ℂ G U} {ρ : Representation ℂ G X}
  [FiniteDimensional ℂ (τ.IntertwiningMap ρ)]
  {b : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ}
  {m : τ.IntertwiningMap ρ →ₗ⋆[ℂ] τ.IntertwiningMap ρ →ₗ[ℂ] ℂ}

/-- The inertia on the intersection with an invariant subspace is the
dimension of the type times the inertia on the copies inside it. -/
theorem IsMultiplicityForm.inertia_on_subrepresentation
    [IsSemisimpleRepresentation ρ] (hm : IsMultiplicityForm (toLinearMapl τ ρ) b m)
    (hs : m.IsSymm) (I : Subrepresentation ρ) :
    let A := copiesIn (toLinearMapl τ ρ) I.toSubmodule
    inertia b (I.toSubmodule ⊓ isotypic τ ρ) =
      (finrank ℂ U * (inertia m A).1, finrank ℂ U * (inertia m A).2) := by
  intro A
  have h : (TensorProduct.lift ((toLinearMapl τ ρ).comp A.subtype)).range =
      I.toSubmodule ⊓ isotypic τ ρ := copiesIn_evaluation_range τ ρ I
  rw [← h]
  exact hm.family_inertia hs A

variable {K V Y : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ V]
  {σ : Representation ℂ K V} {π : Representation ℂ K Y}
  [FiniteDimensional ℂ (σ.IntertwiningMap π)] [IsSemisimpleRepresentation π]
  {h : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ}
  {n : σ.IntertwiningMap π →ₗ⋆[ℂ] σ.IntertwiningMap π →ₗ[ℂ] ℂ}

private theorem scaled_iff {d e a b : ℕ} (hd : 0 < d) (he : 0 < e) :
    a ≤ b ↔ e * (d * a) ≤ d * (e * b) := by
  rw [Nat.mul_left_comm e d a]
  exact ⟨fun h ↦ Nat.mul_le_mul_left d (Nat.mul_le_mul_left e h),
    fun h ↦ Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h hd) he⟩

/-- For two nonzero compact types the multiplicity inequalities are
equivalent to the isotypic inequalities after cross multiplication by the
two dimensions. This compares the actual subspace in the given quotient. -/
theorem multiplicity_inequality_iff_scaled_isotypic [Nontrivial U] [Nontrivial V]
    (hm : IsMultiplicityForm (toLinearMapl τ ρ) b m) (hs : m.IsSymm)
    (hn : IsMultiplicityForm (toLinearMapl σ π) h n) (ht : n.IsSymm)
    (I : Subrepresentation π) :
    inertia m ⊤ ≤ inertia n (copiesIn (toLinearMapl σ π) I.toSubmodule) ↔
      (finrank ℂ V * (inertia b (isotypic τ ρ)).1 ≤
        finrank ℂ U * (inertia h (I.toSubmodule ⊓ isotypic σ π)).1) ∧
      (finrank ℂ V * (inertia b (isotypic τ ρ)).2 ≤
        finrank ℂ U * (inertia h (I.toSubmodule ⊓ isotypic σ π)).2) := by
  have hd : 0 < finrank ℂ U := finrank_pos
  have he : 0 < finrank ℂ V := finrank_pos
  have hf : inertia h (I.toSubmodule ⊓ isotypic σ π) =
      (finrank ℂ V * (inertia n (copiesIn (toLinearMapl σ π) I.toSubmodule)).1,
        finrank ℂ V * (inertia n (copiesIn (toLinearMapl σ π) I.toSubmodule)).2) :=
    hn.inertia_on_subrepresentation ht I
  rw [hm.isotypic_inertia_of_symm hs, hf]
  exact and_congr (scaled_iff hd he) (scaled_iff hd he)

end ClassicalFPP.ABPTV
