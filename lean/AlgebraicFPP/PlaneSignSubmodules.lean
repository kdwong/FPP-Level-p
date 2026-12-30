import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignSubspaces
import AlgebraicFPP.StableComplementProjection

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine.TypeBD.Matrices
open Finset
variable {m : ℕ}

namespace PlaneSigns

variable {β K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : GK.{0} P}
  (e : Module.Basis (PlaneSigns (m+1) × β) ℂ Z.V)

/-- The Lie algebra preserves each tensor product of oriented plane
representations. A compact element acts by the individual plane
determinants, whose product is one. -/
structure PlaneActions (Z : GK.{0} P) (e : Module.Basis (PlaneSigns (m+1) × β) ℂ Z.V) : Prop where
  lie : ∀ X s a, Z.lieAction X (e (s,a)) ∈
    Submodule.span ℂ (Set.range fun a' ↦ e (s,a'))
  compact : ∀ k, ∃ d : Signs (m+1), ∀ (s : PlaneSigns (m+1)) a,
    ∃ t : PlaneSigns (m+1), (∀ i, t.val i = d.val i * s.val i) ∧
      Z.compactAction k (e (s,a)) ∈ Submodule.span ℂ (Set.range fun a' ↦ e (t,a'))

namespace PlaneActions
variable {e} (D : PlaneActions Z e)

private theorem all_degrees (b : Bool) (s : PlaneSigns (m+1))
    (h : ∏ i, s.val i = if b then -1 else 1) :
    Submodule.span ℂ (Set.range fun a ↦ e (s,a)) ≤ space e b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact contains e b (s,a) h

include D in
theorem group_invariant (b : Bool) (k : K) :
    space e b ≤ (space e b).comap (Z.compactAction k) := by
  obtain ⟨d,hd⟩ := D.compact k
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨s,a⟩,rfl⟩
  obtain ⟨t,ht,hm⟩ := hd (sector b s) a
  refine all_degrees (e := e) b t ?_ hm
  simp only [ht, prod_mul_distrib, d.property.2, one_mul, sector_product]

include D in
theorem lie_invariant (b : Bool) (X : g) :
    space e b ≤ (space e b).comap (Z.lieAction X) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨s,a⟩,rfl⟩
  exact all_degrees (e := e) b (sector b s) (sector_product b s) (D.lie X _ a)

/-- The summand of a prescribed parity inside the original representation. -/
def part (D : PlaneActions Z e) (b : Bool) : Subrepresentation Z.obj.ρ where
  toSubmodule := space e b
  apply_mem_toSubmodule := by
    intro w v hv
    rw [← Z.joint_eq]
    exact (stable (ρ := Z.compactAction) (σ := Z.lieAction)
      (space e b) (D.group_invariant b) (D.lie_invariant b)).apply_mem_toSubmodule w hv

end PlaneActions
end PlaneSigns

end ClassicalFPP.SectionNine.TypeBD.Matrices
