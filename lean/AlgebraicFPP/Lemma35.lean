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

/-- Lemma 3.5 for type B, following the unit-step estimate on each
fundamental chain. -/
theorem lemma35_B {r : ℕ}
    (hs : Simple Y) (hw : Simple W) (hχ : HasLeviParameter C W.obj lam)
    (hsub : Y.obj.IsSubquotient ((𝓛).obj W.obj))
    (hkv : (∀ β, 0 < Q.shiftedPairing lam β) → Simple ((𝓛).obj W.obj))
    (S : ClassicalSegmentCoordinates Q lam (Fin (r + 1)))
    (hfull : S.segment = Set.univ)
    (a : Fin (r + 1) → ℝ) (hdecr : Antitone a) (hterminal : 1 < 2 * a (Fin.last r))
    {I : Type*} (size : I → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 1))
    (hcover : ∀ k, ∃ i j, coordinate i j = k)
    (hsigned : ∀ i j, s i j = (S.basis.repr (lam + Q.rhoU) (coordinate i j)).re)
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (hstep : ∀ i (j : Fin (size i)), |s i j.succ - s i j.castSucc| ≤ 1) :
    (∀ β, 0 < Q.shiftedPairing lam β) ∧
      Nonempty (Y.obj ≅ (𝓛).obj W.obj) ∧ LeftWeaklyGoodAt ha Y Q hb := by
  apply at_good_parameter C Y W lam hs hw hχ hsub hkv
  have hgrade (i) : S.basis i Q.grading = 1 := by simp only [S.grading, hfull, Set.mem_univ, ite_true]
  exact terminal_typeB_parabolic_good_range Q lam S.form S.basis S.scale S.scale_ne
    (fun i j ↦ by split_ifs with hij <;> simpa [hij] using S.gram i j) hgrade S.roots
    a hdecr hterminal size s coordinate hcover hsigned habs hmean hstep

/-- Lemma 3.5 for type D. The two terminal coordinates are distinct
positions in the ordered list, even when their absolute values agree. -/
theorem lemma35_D {r : ℕ}
    (hs : Simple Y) (hw : Simple W) (hχ : HasLeviParameter C W.obj lam)
    (hsub : Y.obj.IsSubquotient ((𝓛).obj W.obj))
    (hkv : (∀ β, 0 < Q.shiftedPairing lam β) → Simple ((𝓛).obj W.obj))
    (S : ClassicalSegmentCoordinates Q lam (Fin (r + 2)))
    (hfull : S.segment = Set.univ)
    (a : Fin (r + 2) → ℝ) (hdecr : Antitone a) (hnonzero : ∀ k, 0 < a k)
    (hterminal : 1 < a (Fin.last r).castSucc + a (Fin.last (r + 1)))
    {I : Type*} (size : I → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 2))
    (hcoordinate : ∀ i, Function.Injective (coordinate i))
    (hcover : ∀ k, ∃ i j, coordinate i j = k)
    (hsigned : ∀ i j, s i j = (S.basis.repr (lam + Q.rhoU) (coordinate i j)).re)
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (hstep : ∀ i (j : Fin (size i)), |s i j.succ - s i j.castSucc| ≤ 1) :
    (∀ β, 0 < Q.shiftedPairing lam β) ∧
      Nonempty (Y.obj ≅ (𝓛).obj W.obj) ∧ LeftWeaklyGoodAt ha Y Q hb := by
  apply at_good_parameter C Y W lam hs hw hχ hsub hkv
  have hgrade (i) : S.basis i Q.grading = 1 := by simp only [S.grading, hfull, Set.mem_univ, ite_true]
  exact terminal_typeD_parabolic_good_range Q lam S.form S.basis S.scale S.scale_ne
    (fun i j ↦ by split_ifs with hij <;> simpa [hij] using S.gram i j) hgrade S.roots
    a hdecr hnonzero hterminal size s coordinate hcoordinate hcover hsigned habs hmean hstep

end ClassicalSelection
end ClassicalFPP.ABPTV
