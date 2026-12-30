import ClassicalFPP.CentralAffineSubspace

/-! A real representative of a central character in a prescribed affine subspace. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PositiveCartan
attribute [local instance 100] LieRing.ofAssociativeRing
open LieAlgebra UniversalEnvelopingAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "R" => C.rootSystem
local notation "W" => C.rootSystem.weylGroup
local notation "E" w:arg => RootPairing.Equiv.weightEquiv C.rootSystem C.rootSystem (Subtype.val (w : W))

/-- Every real infinitesimal character satisfying the central relations
of the family has a real representative in its affine span. -/
theorem central_affine_real {I : Type*} (ξ : I → Module.Dual ℂ C.h)
    (a : Module.Dual ℂ C.h) (S : Submodule ℂ (Module.Dual ℂ C.h))
    (ha : ∀ i, ξ i - a ∈ S)
    (ν : C.rootSystem.rootSpan ℝ)
    (hν : ∀ z : C.Center, (∀ i, C.centralCharacter (ξ i) z = 0) → C.centralCharacter ν z = 0) :
    ∃ μ : C.rootSystem.rootSpan ℝ, μ.val - a ∈ S ∧ C.centralCharacter ν = C.centralCharacter μ := by
  obtain ⟨w,hw⟩ := C.central_affine_subspace ξ a S ha ν hν
  let l := (w.val.weightEquiv (R) (R)).toLinearMap.restrictScalars ℝ
  have hl : (R).rootSpan ℝ ≤ ((R).rootSpan ℝ).comap l := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change w • (R).root i ∈ (R).rootSpan ℝ
    rw [(R).weylGroup_apply_root]
    exact Submodule.subset_span ⟨_,rfl⟩
  exact ⟨⟨w • ν.val,hl ν.property⟩,hw,((C.centralCharacter_eq_iff _ _).mpr ⟨w,rfl⟩).symm⟩

end ClassicalFPP.PositiveCartan
