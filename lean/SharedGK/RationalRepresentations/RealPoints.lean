import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.SmoothRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRealForm

/-! Restriction to the real compact form of an algebraic Harish–Chandra pair. -/

noncomputable section
open Representation
open scoped TensorProduct Manifold ContDiff

namespace Langlands.RealCoveringGroups.ComplexifiedPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {EG HG G EK HK K V : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (inferInstance : ENat.LEInfty (3 : ℕ∞ω)).out)
local instance : LieRing (GroupLieAlgebra IG G) := by infer_instance
local instance : LieAlgebra ℝ (GroupLieAlgebra IG G) := by infer_instance


variable [CompactSpace K] [T2Space G] [T2Space K]
  [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EK]
  [CompleteSpace EK] [LieGroup IK ∞ K]
  {i : K →* G} (A : ComplexifiedPair (IC := IK) (IG := IG) i)
  {ρ : Representation ℂ K V} {π : Representation ℂ A.K V}
  {σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V}

omit [CompleteSpace EG] [TopologicalSpace K] [CompactSpace K] [T2Space G] [T2Space K]
    [FiniteDimensional ℝ EG] in
set_option backward.isDefEq.respectTransparency false in
private theorem adjoint_eq (i : K →* G) (k : K) (X : ℂ ⊗[ℝ] GroupLieAlgebra IG G) :
    complexifiedGroupAdjoint (I := IG) i k X =
      TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
        (mfderiv IG IG (fun g : G ↦ i k * g * (i k)⁻¹) 1).toLinearMap X := by
  induction X using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add X Y hX hY => rw [map_add, map_add, hX, hY]
  | tmul z Y => rw [complexifiedGroupAdjoint_tmul, TensorProduct.map_tmul]; rfl

/-- The analytic identities follow for every module of the algebraic pair,
including the terms of its resolutions. -/
theorem smoothCompatibility (h : IsGKModule A.pair π σ) :
    SmoothCompactCompatibility (IG := IG) (IK := IK) i (π.comp A.r) σ := by
  refine ⟨A.smooth_map, A.compact.smooth_restriction h.1, ?_, ?_⟩
  · intro k X v
    have e := h.2.1 (A.r k) X v
    rw [A.adjoint, adjoint_eq] at e
    exact e
  · intro S hS hs v Y
    exact A.finite_derivative h hS hs ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩ v Y

set_option backward.isDefEq.respectTransparency false in
/-- With the Lie action fixed, the extension is unique on the given vector space. -/
theorem compatible_iff_unique_action :
    SmoothCompactCompatibility (IG := IG) (IK := IK) i ρ σ ↔
      ∃! π : Representation ℂ A.K V, IsGKModule A.pair π σ ∧ π.comp A.r = ρ := by
  constructor
  · intro h
    exact A.existsUnique_action h.isSmoothLocallyFinite
      (fun k X v ↦ by rw [adjoint_eq]; exact h.covariance k X v) h.differential
  · rintro ⟨π, ⟨hπ, rfl⟩, _⟩
    exact A.smoothCompatibility hπ

/-- For a prescribed rational action, compatibility can be tested on
the compact real form alone. -/
theorem isGKModule_iff_smoothCompatibility (hr : A.pair.group.IsRational π) :
    IsGKModule A.pair π σ ↔
      SmoothCompactCompatibility (IG := IG) (IK := IK) i (π.comp A.r) σ := by
  refine ⟨A.smoothCompatibility, fun h ↦ ?_⟩
  obtain ⟨τ, ⟨hτ, e⟩, _⟩ := A.compatible_iff_unique_action.mp h
  have u := A.compact.existsUnique_rational_extension h.isSmoothLocallyFinite
  have eq : τ = π := u.unique ⟨hτ.1, e⟩ ⟨hr, rfl⟩
  exact eq ▸ hτ

/-- For a prescribed rational action, all three conditions may be read
on the real compact form and on the complexified Lie algebra. -/
theorem isHarishChandraModule_iff_smoothCompatibility (hr : A.pair.group.IsRational π) :
    IsHarishChandraModule A.pair π σ ↔
      SmoothCompactCompatibility (IG := IG) (IK := IK) i (π.comp A.r) σ ∧
      IsAdmissible (I := IK) (π.comp A.r) ∧ IsFinitelyGeneratedLieAction σ :=
  and_congr (A.isGKModule_iff_smoothCompatibility hr)
    (and_congr_left fun _ ↦ (A.compact.admissible_iff hr).symm)

/-- The Harish–Chandra condition adds precisely finite multiplicities and
finite generation to the analytic identities on this compact real form. -/
theorem harishChandra_iff_unique_action :
    SmoothCompactCompatibility (IG := IG) (IK := IK) i ρ σ ∧
      IsAdmissible (I := IK) ρ ∧ IsFinitelyGeneratedLieAction σ ↔
    ∃! π : Representation ℂ A.K V, IsHarishChandraModule A.pair π σ ∧ π.comp A.r = ρ := by
  constructor
  · rintro ⟨hc, ha, hf⟩
    obtain ⟨π, ⟨hπ, he⟩, hu⟩ := A.compatible_iff_unique_action.mp hc
    refine ⟨π, ⟨⟨hπ, (A.compact.admissible_iff hπ.1).mp ?_, hf⟩, he⟩,
      fun τ ht ↦ hu τ ⟨ht.1.1, ht.2⟩⟩
    rwa [he]
  · rintro ⟨π, ⟨⟨hπ, ha, hf⟩, rfl⟩, _⟩
    exact ⟨A.smoothCompatibility hπ, (A.compact.admissible_iff hπ.1).mpr ha, hf⟩

end Langlands.RealCoveringGroups.ComplexifiedPair
