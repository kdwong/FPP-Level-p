import SharedGK.Modules.Basic
import SharedGK.BottomLayer.LeftSelection
import AlgebraicFPP.LeftRealization
import SharedGK.LowestTypes.GoodRange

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


/-- The constituent and parameter furnished by the left version of
Theorem 2.3. The parabolic and the inducing module are retained. -/
theorem chosen {δ : CompactType A₀} {μ a : C.Weight}
    (h : SelectedLeft C Y δ μ a) :
    ∃ (Z : HC.{0} J) (ξ : C.Weight) (η : Module.Dual ℂ Q.C.h),
      Simple Z ∧ WeightIdentities C Y Z μ a ξ η ∧
        Y.obj.IsSubquotient ((𝓛).obj Z.obj) := by
  obtain ⟨Z,hZ,ξ,η,N,k,q,hk,hq,hw,_⟩ := h
  exact ⟨Z,ξ,η,hZ,hw,N,k,q,hk,hq⟩

/-- The good-range step in Lemmas 3.4 and 3.5. The irreducibility
implication is the good-range assertion of [KV95, Theorem 0.50]
at the specified inducing module. -/
theorem at_good_parameter
    (hs : Simple Y) (hw : Simple W) (hχ : HasLeviParameter C W.obj lam)
    (hsub : Y.obj.IsSubquotient ((𝓛).obj W.obj))
    (hkv : (∀ β, 0 < Q.shiftedPairing lam β) → Simple ((𝓛).obj W.obj))
    (hg : ∀ β, 0 < Q.shiftedPairing lam β) :
    (∀ β, 0 < Q.shiftedPairing lam β) ∧
      Nonempty (Y.obj ≅ (𝓛).obj W.obj) ∧ LeftWeaklyGoodAt ha Y Q hb := by
  haveI : Simple Y.obj := (HC.simple_iff Y).mp hs
  haveI : Simple ((𝓛).obj W.obj) := hkv hg
  have hi := hsub.nonempty_iso
  exact ⟨hg,hi,W,lam,hw,hχ,fun β ↦ (hg β).le,hi⟩

end ClassicalSelection
end ClassicalFPP.ABPTV
