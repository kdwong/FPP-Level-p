import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralLinearRoot
import AlgebraicFPP.IntegralCartanAxes
import AlgebraicFPP.QuaternionicHighest
import AlgebraicFPP.QuaternionicPositiveCartan

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Langlands.LinearAlgebraicGroups TauCeti.Comodule
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

open SectionNine.TypeC
variable {n : ℕ}

/-- For the quaternionic form each compact coordinate circle is the
restriction of a coroot of the complex special linear group. -/
theorem quaternionic_matrix_torus :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    ∀ {D : CompactWeightData P} (M : Matrices D n),
      Nonempty (CompactTorusMap D M.axes 1) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  intro D M
  apply compact_torus_of_integral_axes (H := H) h D M.axes 1 M.fullCartan
    (fun i ↦ M.embed (M.axes i)) (fun i ↦ (one_smul ℂ _).symm)
  intro i
  apply M.fullCoordinates.integral_difference (i := .inl i) (j := .inr i) _ (by simp)
  rintro (k|k)
  · have he : M.fullCoordinates.e (.inl k) (M.embed (M.axes i)) = M.q (M.axes i) k :=
      M.coordinates_inl 0 k (M.axes i)
    rw [he]
    simp [M.axes_apply,Pi.single_apply,eq_comm]
  · have he : M.fullCoordinates.e (.inr k) (M.embed (M.axes i)) = -M.q (M.axes i) k :=
      M.coordinates_inr 0 k (M.axes i)
    rw [he]
    simp [M.axes_apply,Pi.single_apply,eq_comm]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
