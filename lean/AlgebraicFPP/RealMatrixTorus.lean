import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralLinearRoot
import AlgebraicFPP.IntegralCartanAxes
import AlgebraicFPP.RealCompactRho
import AlgebraicFPP.RealPositiveCartan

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

open SectionNine.TypeBD
variable {n : ℕ} {odd : Bool}

/-- In the real special linear group a primitive rotation has diagonal
entries 1 and −1 on the two isotropic lines. It is a full coroot. -/
theorem real_matrix_torus :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    ∀ {D : CompactWeightData P} (M : Matrices D n odd),
      Nonempty (CompactTorusMap D M.axes 1) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  intro D M
  apply compact_torus_of_integral_axes (H := H) h D M.axes 1 M.fullCartan
    (fun i ↦ M.embed (M.axes i)) (fun i ↦ (one_smul ℂ _).symm)
  intro i
  apply M.fullCoordinates.integral_difference (i := .inr (.inl i)) (j := .inr (.inr i))
    _ (by simp)
  intro k
  have he : M.fullCoordinates.e k (M.embed (M.axes i)) = entries (M.q (M.axes i)) k :=
    M.entry_embed 0 k (M.axes i)
  rw [he]
  rcases k with k|k|k <;> simp [entries,M.axes_apply,Pi.single_apply,eq_comm]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
