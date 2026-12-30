import SharedGK.Modules.Basic
import AlgebraicFPP.CompactColumnInvolution
import AlgebraicFPP.ScalarCircleClosedCoordinates
import AlgebraicFPP.CompactRealization
import SharedGK.HermitianForms.Hermitian

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups

open Matrix TauCeti.GeneralLinear
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} (R : P.Presentation)
  {n : ℕ} (ρ : Representation ℂ R.K (Fin n → ℂ))

theorem compact_conjugation_of_closed (K : CompactRealization A)
    (h : ClosedColumns R.pair.group ρ)
    (hu : ∀ k, arrayOf (ρ (realPointsIn R.pointsEquiv k)) ∈
      unitary (Matrix (Fin n) (Fin n) ℂ)) :
    CompactConjugation ρ (compactSigma R.pointsEquiv) := by
  refine conjugation_of_real_points R.pointsEquiv ρ ?_ ?_ hu
  · exact fun a b e ↦ K.separating a b fun k ↦ e _
  · obtain ⟨r,_,hr⟩ := h
    intro i j
    refine ⟨R.coord.symm (r (genericMatrix ℂ n i j)),?_⟩
    intro k
    change R.pair.group.point k (R.coord (R.coord.symm _)) = _
    rw [R.coord.apply_symm_apply]
    exact hr k i j

end ABPTV.ScalarCircle
end ClassicalFPP
