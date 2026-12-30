import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralOrthogonalAxes
import AlgebraicFPP.IntegralCartanAxes
import AlgebraicFPP.OrthogonalLinearTorus
import ClassicalFPP.SectionEightDiagonalBasis
import AlgebraicFPP.StarLattice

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

open SectionEight
variable {n : ℕ} [Nontrivial (Fin n)]

/-- On a linear real form the doubled diagonal axes of the quaternionic
orthogonal group integrate in the given compact group. -/
theorem star_spin_torus :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    ∀ {D : CompactWeightData P} (M : StarCoordinates D n),
      Nonempty (SectionSeven.SpinTorus D M.axes) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  intro D M
  let x := fun i : Fin n ↦ -(i.val : ℝ)
  have hx : StrictAnti x := by
    intro i j hij
    exact neg_lt_neg (Nat.cast_lt.mpr hij)
  let S := M.chamber hx
  let a := fun i ↦ S.embed (M.axes i)
  have ha (i j : Fin n) : S.basis i (a j) = if j = i then 1 else 0 := by
    rw [S.basis_apply]
    unfold a
    rw [LieEquiv.symm_apply_apply,M.basis_axes]
  exact spin_torus_of_orthogonal_roots (H := H) h D M.axes S.cartan a (Fin 0)
    S.basis S.root_range (fun i ↦ rfl) ha

theorem star_linear_torus :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    ∀ {D : CompactWeightData P} (M : StarCoordinates D n),
      Nonempty (CompactTorusMap D M.axes 2) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  intro D M
  obtain ⟨T⟩ := star_spin_torus (H := H) h M
  exact ⟨T.toTorusMap⟩

end InvariantDifferentials
end ABPTV
end ClassicalFPP
