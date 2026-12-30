import SharedGK.Modules.Basic
import AlgebraicFPP.RealOrthogonalRestriction
import ClassicalFPP.SectionNineRestriction
import AlgebraicFPP.Coordinates

/-! A normalizer acting on a lowest compact representation of the full group. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open LieAlgebra CategoryTheory
namespace SectionNine

variable {A₀ g₀ V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation)
    (D : CompactWeightData P) (X : HC.{0} R.pair)
    [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (hred : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
    (π : Representation ℂ R.K V)
    (hr : ∃ c : RationalRepresentation A₀ V, R.action c = π)
    (hl : ∀ δ : CompactType A₀, ∀ f : Representation.IntertwiningMap (R.action δ.action) π,
      f.toLinearMap ≠ 0 → D.IsLowestJoint R X.obj.toJointRepresentation δ)

include hred hr hl in
/-- If every constituent of the restriction is a lowest type, its
isotypic subspace lies in the first level and contains an entire
lowest isotypic component. -/
theorem lowest_isotypic_interval :
    isotypic π X.obj.compactAction ≤ ABPTV.firstLevel R D X ∧
    ∃ δ : CompactType A₀, D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction δ ∧
      δ.isotypic (inCoordinates (P := P.pairCoordinates) R X).coaction ≤
        isotypic π X.obj.compactAction := by
  constructor
  · exact restricted_lowest R D X (π := π) (ν := X.obj.compactAction)
      (j := MonoidHom.id _) hred (Representation.IntertwiningMap.id _) hr hl
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨δ,hδ,f,hf⟩ := lowestRestriction_of_rational R D X hred hr hl x hx
  letI := compact_irreducible R δ
  have hsur := (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right (by
    intro h
    apply hf
    rw [h]
    rfl)
  refine ⟨δ,(D.lowest_joint_iff (R := R) (inCoordinates (P := P.pairCoordinates) R X) δ).mp hδ,?_⟩
  rw [← inCoordinates_isotypic]
  change ∀ ⦃v⦄, v ∈ isotypic (R.action δ.action) X.obj.compactAction →
    v ∈ isotypic π X.obj.compactAction
  intro v hv
  refine map_isotypic (π := R.action δ.action) (ρ := X.obj.compactAction)
    (f := LinearMap.id) (L := isotypic π X.obj.compactAction) ?_ v hv
  intro a u
  obtain ⟨w,rfl⟩ := hsur u
  exact ⟨a.comp f ⊗ₜ[ℂ] w,rfl⟩

include hred hr hl in
/-- The normalizer preserves the sum of the lowest constituents,
including when the two signs of a terminal entry are distinct. -/
theorem first_level_of_normalized_restriction
    (α : R.K → R.K) (e : X.obj.V →ₗ[ℂ] X.obj.V) (t : V ≃ₗ[ℂ] V)
    (he : ∀ k v, e (X.obj.compactAction (α k) v) = X.obj.compactAction k (e v))
    (ht : ∀ k w, t (π k w) = π (α k) (t w)) :
    ∃ δ : CompactType A₀, D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction δ ∧
      ∀ v ∈ δ.isotypic (inCoordinates (P := P.pairCoordinates) R X).coaction,
        e v ∈ ABPTV.firstLevel R D X := by
  obtain ⟨h,δ,hδ,hi⟩ := lowest_isotypic_interval R D X hred π hr hl
  exact ⟨δ,hδ,fun v hv ↦ h (conjugate_isotypic π π X.obj.compactAction α e t he ht v (hi hv))⟩

end SectionNine
end ClassicalFPP
