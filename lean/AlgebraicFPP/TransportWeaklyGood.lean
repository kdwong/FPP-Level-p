import SharedGK.Modules.Basic
import AlgebraicFPP.TransportInducingHC
import AlgebraicFPP.TransportParabolic
import AlgebraicFPP.TransportPairIdentification
import AlgebraicFPP.Symplectic.CoordinateGrading

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace CartanPair
variable {g h : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  (e : g ≃ₗ⁅ℝ⁆ h)

local notation "E" => complexificationLieEquiv e

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (Q : CartanPair A h)
open TauCeti.Comodule

open Langlands.HarishChandra ABPTV RationalComodule SectionTen
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [r : Q.pairCoordinates.Presentation] [s : (inRealCoordinates e Q).pairCoordinates.Presentation]

local notation "P₁" => inRealCoordinates e Q
local notation "j" => inRealCoordinates_identifies e Q

/-- Transport of a proper weakly good realization from the matrix
coordinates back to the given real Lie algebra. -/
theorem inRealCoordinates_weaklyGood (hred : ReductiveLevis P₁)
    (Y : HC.{0} s.pair)
    (hy : HasProperWeaklyGoodRangeRealization r ((j).reverse.pullHC r.separates Y)) :
    HasProperWeaklyGoodRangeRealization s Y := by
  obtain ⟨B, hB, bB, R, rR, Z, ξ, hs, hχ, hw, hi⟩ := hy
  letI := rR
  let U := transportParabolic e Q R
  letI rU := restrictedPresentation U (hred U)
  let t : CartanTransport U.C.h R.C.h := (R.C.imageTransport (E).symm).symm
  have hp : t.Positive U.C.positiveElement R.C.positiveElement :=
    (R.C.image_positive (E).symm).symm
  have hg : t.e U.grading = R.grading :=
    (R.C.imageTransport (E).symm).e.symm_apply_apply _
  have hm : U.C.h.map (E).toLieHom = R.C.h := t.subalgebra_map
  have he : E U.grading.val = R.grading.val := (E).apply_symm_apply _
  let d := ParabolicCoordinates.of_grading (j) R U rR.separates rU.separates hm he
  exact ParabolicCoordinates.inducingHC t hp hg d rfl
    ((j).reverse.pullHC r.separates Y) Y ((j).pullCancel s.separates r.separates Y)
    Z ξ hs hχ hw hi

end CartanPair
end ClassicalFPP
