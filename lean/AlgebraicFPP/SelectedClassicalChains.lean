import SharedGK.Modules.Basic
import AlgebraicFPP
import AlgebraicFPP.Lemma34
import AlgebraicFPP.LeftGoodRange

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
variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]


variable (Y : HC.{0} (ambient P C.ambient_isLinearlyReductive))

/-- Theorem 2.3 and the initial segment test of Lemma 3.4. For the prescribed
lowest type one obtains a single inducing module and a single parameter. The
same choices work for every description of this parabolic in root coordinates.
The only range theorem used is good-range irreducibility for left induction. -/
theorem lemma34_of_theorem23
    (δ : CompactType A₀) (μ a : C.Weight) (hs : Simple Y)
    (hl : D.IsLowestJoint R Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (hΛ : C.IsLambdaA μ a)
    (hq : C.ContainsLambdaAParabolic a) (hkv : LeftGoodRangeIrreducibility (P := P) ha) :
    ∃ (Z : HC.{0} J) (ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h),
      Simple Z ∧ WeightIdentities C Y Z μ a ξ lam ∧
      Y.obj.IsSubquotient ((𝓛).obj Z.obj) ∧
      ∀ {κ : Type} [Fintype κ] (S : ClassicalSegmentCoordinates Q lam κ),
        S.segment.Nonempty → ∀ {ℓ h : ℝ}, 0 < h → ℓ < h →
        (∀ i ∈ S.segment, h ≤ (S.basis.repr (lam + Q.rhoU) i).re) →
        (∀ j ∉ S.segment, |(S.basis.repr (lam + Q.rhoU) j).re| ≤ ℓ) →
        (∀ β, 0 < Q.shiftedPairing lam β) ∧
          Nonempty (Y.obj ≅ (𝓛).obj Z.obj) ∧ LeftWeaklyGoodAt ha Y Q hb := by
  have sel := ClassicalFPP.theorem23_left C Y δ μ a hs hl hw hΛ hq
  obtain ⟨Z,ξ,lam,hZ,hid,hsub⟩ := chosen C Y sel
  refine ⟨Z,ξ,lam,hZ,hid,hsub,?_⟩
  intro κ _ S hi ℓ h hh hlh hhigh hlow
  exact lemma34 C Y Z lam hs hZ hid.2.2.2.1 hsub
    (hkv Q hb Z lam hZ hid.2.2.2.1) S hi hh hlh hhigh hlow

end ClassicalSelection
end ClassicalFPP.ABPTV
