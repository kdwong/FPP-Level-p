import SharedGK.Modules.Basic
import AlgebraicFPP.Lemma34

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
    {δ : CompactType A₀} {μ a : C.Weight} (sel : SelectedLeft C Y δ μ a)

/-- The Harish-Chandra module furnished by the left bottom-layer correspondence. -/
abbrev inducingModule : HC.{0} J := (chosen C Y sel).choose

/-- The corresponding Levi parameter, with the nilradical shift still removed. -/
abbrev leviParameter : Module.Dual ℂ Q.C.h :=
  (chosen C Y sel).choose_spec.choose_spec.choose

local notation "W₀" => inducingModule C Y sel
local notation "ξ₀" => leviParameter C Y sel

theorem inducing_data :
    Simple (W₀) ∧ HasLeviParameter C (W₀).obj ξ₀ ∧
      HasInfinitesimalCharacter Y.obj.lieAction (Q.C.centralCharacter (ξ₀ + Q.rhoU)) ∧
      Y.obj.IsSubquotient ((𝓛).obj (W₀).obj) := by
  obtain ⟨hw,hi,hs⟩ := (chosen C Y sel).choose_spec.choose_spec.choose_spec
  exact ⟨hw,hi.2.2.2.1,hi.2.2.2.2,hs⟩

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]


/-- Lemma 3.4 for the selected constituent. The shift and subquotient
are those of the same application of Theorem 2.3. The irreducibility
input is restricted to this inducing representation. -/
theorem lemma34_selected {κ : Type*} [Fintype κ]
    (hs : Simple Y)
    (hkv : (∀ β, 0 < Q.shiftedPairing ξ₀ β) → Simple ((𝓛).obj (W₀).obj))
    (S : ClassicalSegmentCoordinates Q ξ₀ κ)
    (hi : S.segment.Nonempty) {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    (hhigh : ∀ i ∈ S.segment, h ≤ (S.basis.repr (ξ₀ + Q.rhoU) i).re)
    (hlow : ∀ j ∉ S.segment, |(S.basis.repr (ξ₀ + Q.rhoU) j).re| ≤ ℓ) :
    (∀ β, 0 < Q.shiftedPairing ξ₀ β) ∧
      Nonempty (Y.obj ≅ (𝓛).obj (W₀).obj) ∧ LeftWeaklyGoodAt ha Y Q hb := by
  obtain ⟨hw,hχ,_,hsub⟩ := inducing_data C Y sel
  exact lemma34 C Y (W₀) ξ₀ hs hw hχ hsub hkv S hi hh hlh hhigh hlow


end ClassicalSelection
end ClassicalFPP.ABPTV
