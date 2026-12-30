import ClassicalFPP.SectionSevenAlgebraicSplitting
import ClassicalFPP.PairTensor

/-! Lemma 7.5 on an algebraic joint module. -/

noncomputable section
open Module Representation Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V K : Type} [LieRing g] [LieAlgebra ℂ g] [Group K]
    [AddCommGroup V] [Module ℂ V] {χ : K →* ℤˣ} {r : K}
    {ρ : Representation ℂ K V} {π : g →ₗ⁅ℂ⁆ End ℂ V}

namespace Orientation

/-- The two eigenspaces are complementary inequivalent simple
modules for the Lie algebra and the positive compact subgroup. -/
structure Splits (T : Orientation χ ρ) (π : g →ₗ⁅ℂ⁆ End ℂ V) : Prop where
  complementary : IsCompl (T.part 1).toSubmodule (T.part (-1)).toSubmodule
  plus : SimplePart π (T.part 1)
  minus : SimplePart π (T.part (-1))
  noForward : ∀ f : (T.part 1).toRepresentation.IntertwiningMap (T.part (-1)).toRepresentation,
    LieCompatible π (U := T.part 1) (W := T.part (-1)) f → f = 0
  noBackward : ∀ f : (T.part (-1)).toRepresentation.IntertwiningMap (T.part 1).toRepresentation,
    LieCompatible π (U := T.part (-1)) (W := T.part 1) f → f = 0

theorem algebraic (T : Orientation χ ρ) (R : Reflection χ r)
    (ir : JointlyIrreducible ρ π) (sc : ScalarEndomorphisms ρ π)
    (cov : ∀ X, ∃ Y, ∀ v, π X (ρ r v) = ρ r (π Y v))
    (comm : ∀ X v, T.op (π X v) = π X (T.op v)) : T.Splits π := by
  let _ := ir.1
  have hp := T.nonzero R (ε := 1) (by simp)
  have hm := T.nonzero R (ε := -1) (by simp)
  have hs (a) : LieStable π (T.part a).toSubmodule := by
    intro X v hv
    change π X v ∈ T.op.eigenspace a
    rw [End.mem_eigenspace_iff, comm, End.mem_eigenspace_iff.mp
      (show v ∈ T.op.eigenspace a from hv), map_smul]
  have dis : Disjoint (T.part 1).toSubmodule (T.part (-1)).toSubmodule :=
    T.op.eigenspaces_iSupIndep.pairwiseDisjoint (show (1 : ℂ) ≠ -1 by norm_num)
  have back : ∀ v ∈ (T.part (-1)).toSubmodule, ρ r v ∈ (T.part 1).toSubmodule := by
    simpa only [neg_neg] using T.swap R (-1)
  have hc : IsCompl (T.part 1).toSubmodule (T.part (-1)).toSubmodule := by
    refine ⟨dis, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    conv_lhs => rw [← R.joint_span ir cov (T.part 1) (hs 1) hp]
    have he : (T.part 1).toSubmodule.map (ρ r) ≤ (T.part (-1)).toSubmodule := by
      rintro _ ⟨x, hx, rfl⟩
      exact T.swap R 1 x hx
    exact sup_le_sup_left he _
  exact ⟨hc, R.joint_simple ir cov (hs 1) hp dis (T.swap R 1),
    R.joint_simple ir cov (hs (-1)) hm dis.symm back,
    R.joint_inequivalent cov sc hc (hs 1) (hs (-1)) (T.swap R 1),
    R.joint_inequivalent cov sc hc.symm (hs (-1)) (hs 1) back⟩

end Orientation

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hk : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (X : Representations.{0} P)

include hk in
/-- Algebraic form of the index-two assertion of Lemma 7.5.
Irreducibility is required on the full group only. -/
theorem lemma75 (hi : X.IsIrreducible) (ha : X.IsHarishChandra)
    (R : Reflection χ r)
    (T : Orientation χ ((pointRepresentation X.coaction).comp κ))
    (comm : ∀ Y v, T.op (X.action Y v) = X.action Y (T.op v)) :
    T.Splits X.action := by
  refine T.algebraic R (joint_irreducible κ hk X hi) (joint_scalar κ hk X hi ha) ?_ comm
  let σ : Representation ℂ K X.V := (pointRepresentation X.coaction).comp κ
  intro Y
  refine ⟨atPoint (κ r).ofConv P.adjoint Y, fun v ↦ ?_⟩
  have h : σ r (X.action Y (σ r v)) =
      X.action (atPoint (κ r).ofConv P.adjoint Y) (σ r (σ r v)) :=
    X.atPoint_action (κ r).ofConv Y (σ r v)
  rw [R.twice] at h
  have he := congrArg (σ r) h
  rw [R.twice] at he
  exact he

end ClassicalFPP.SectionSeven
