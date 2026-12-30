import AlgebraicFPP.CompactStabilizerTangent
import AlgebraicFPP.ChangeCompactGroup
import ClassicalFPP.SectionTenSubgroup
import ClassicalFPP.ParabolicCompactGrading

/-! The compact Levi as a stabilizer on points and on tangent spaces. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open SectionTen RationalComodule
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hb : IsLinearlyReductive.{0} B)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => (Q.grading : 𝔤)

/-- This characterization of the complex points does not require
a prior reductivity assertion for the compact Levi. -/
theorem compact_stabilizer_points (k : Points (ℂ ⊗[ℝ] A)) :
    (∃ l : Points B, pointPullback Q.restriction l = k) ↔
      (ambient P ha).adjoint k H = H := by
  change _ ↔ atPoint k.ofConv P.adjoint H = H
  rw [← rationalStabilizerIdeal_le_ker_iff_atPoint]
  have h : RingHom.ker Q.restriction.toAlgHom.toRingHom =
      rationalStabilizerIdeal P.adjoint.coact H := Q.restriction_kernel
  rw [← h]
  constructor
  · rintro ⟨l,rfl⟩ x hx
    change Q.restriction x = 0 at hx
    change l.ofConv (Q.restriction x) = 0
    rw [hx,map_zero]
  intro hk
  let f := Q.restriction.toAlgHom.liftOfSurjective Q.restriction_surjective k.ofConv hk
  exact ⟨WithConv.toConv f,WithConv.ext (AlgHom.liftOfSurjective_comp _ Q.restriction_surjective _ hk)⟩


theorem leviStabilizer : Stabilizer (compactMap Q ha hb) H :=
  ⟨compactMap_injective Q ha hb, Q.restriction_surjective,
    compact_stabilizer_points Q ha, compact_stabilizer_tangent Q⟩

end ClassicalFPP.ABPTV
