import SharedGK.Modules.Basic
import AlgebraicFPP.LeftSelectedRange
import ClassicalFPP.SectionThreeGoodRangeRealization

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV
namespace ClassicalSelection

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP.SectionThree

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "ha" => C.ambient_isLinearlyReductive
local notation "hb" => C.levi_isLinearlyReductive
local notation "H" => ambient P ha
local notation "J" => levi Q hb
local notation "R" => ambientPresentation P ha
local notation "L" => leviPresentation Q hb
local notation "𝓛" => leftInduction Q ha hb Q.degree
variable (Y : HC.{0} (ambient P C.ambient_isLinearlyReductive))
    (W : HC.{0} (levi Q C.levi_isLinearlyReductive))
    (lam : Module.Dual ℂ Q.C.h)

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

/-- Lemma 3.4. The parameter is tested after restoring the full
nilradical shift. The isomorphism is for the given proper parabolic
and left derived induction in degree S. -/
theorem lemma34 {κ : Type*} [Fintype κ]
    (hs : Simple Y) (hw : Simple W) (hχ : HasLeviParameter C W.obj lam)
    (hsub : Y.obj.IsSubquotient ((𝓛).obj W.obj))
    (hkv : (∀ β, 0 < Q.shiftedPairing lam β) → Simple ((𝓛).obj W.obj))
    (S : ClassicalSegmentCoordinates Q lam κ)
    (_hsegment : S.segment.Nonempty) {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    (hhigh : ∀ i ∈ S.segment, h ≤ (S.basis.repr (lam + Q.rhoU) i).re)
    (hlow : ∀ j ∉ S.segment, |(S.basis.repr (lam + Q.rhoU) j).re| ≤ ℓ) :
    (∀ β, 0 < Q.shiftedPairing lam β) ∧
      Nonempty (Y.obj ≅ (𝓛).obj W.obj) ∧ LeftWeaklyGoodAt ha Y Q hb := by
  apply at_good_parameter C Y W lam hs hw hχ hsub hkv
  exact separated_classical_parabolic_good_range Q lam S.form S.basis
    S.scale S.scale_ne S.gram S.segment S.grading S.roots hh hlh hhigh hlow

end ClassicalSelection
end ClassicalFPP.ABPTV
