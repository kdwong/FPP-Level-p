import SharedGK.Modules.Basic
import AlgebraicFPP.ChainGapSelection
import AlgebraicFPP.Lemma35
import ClassicalFPP.SectionThreeTerminalCoordinates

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
local notation "Rₐ" => ambientPresentation P ha
local notation "L" => leviPresentation Q hb
local notation "𝓛" => leftInduction Q ha hb Q.degree
variable (Y : HC.{0} (ambient P C.ambient_isLinearlyReductive))
    (W : HC.{0} (levi Q C.levi_isLinearlyReductive))
    (lam : Module.Dual ℂ Q.C.h)

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]


/-- Lemma 3.5 for type B, using the bottom-layer transfers on the individual
unitary chains. The sum and step estimates are consequences of those transfers. -/
theorem lemma35_B_of_transfer {r : ℕ}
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
    {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
    {Q' : ProperThetaStableParabolic P B'} [Q'.ambientPair.Presentation]
    {C' : BottomLayerCartan D Q'} :
    letI : P.pairCoordinates.Presentation := Rₐ
    ∀ (U : BottomLayerInput C' Y) (h23 : Theorem23Statement P)
    {b : (U.selectedLevi h23).LeviForm}
    (T : ∀ i, SectionThree.TerminalUnitaryChain U h23 b (s i))
    (F : InvariantHermitianForm (P := P) Rₐ Y)
    (hf : F.Nondegenerate) (hb' : b.toForm.Nondegenerate)
    (hp : F.PositiveOnFirstNoncompactLevel D)
    (hc : ∀ i k, 0 < ((T i).datum.block k).content),
    (∀ β, 0 < Q.shiftedPairing lam β) ∧
      Nonempty (Y.obj ≅ (𝓛).obj W.obj) ∧ LeftWeaklyGoodAt ha Y Q hb := by
  intro U h23 b T F hf hb' hp hc
  letI : P.pairCoordinates.Presentation := Rₐ
  apply lemma35_B C Y W lam hs hw hχ hsub hkv S hfull a hdecr hterminal
    size s coordinate hcover hsigned habs
  · intro i
    have hspos (j) : 0 < s i j := by
      refine SectionThree.TerminalUnitaryChain.positive_of_terminal U h23 (T i)
        F hf hb' hp (hc i) ?_ ?_ j
      · intro l hl
        have h := habs i l
        rw [hl, abs_zero] at h
        have hm := hdecr (Fin.le_last (coordinate i l))
        linarith
      · intro l m hlm
        rw [habs, habs]
        have hl' := hdecr (Fin.le_last (coordinate i l))
        have hm' := hdecr (Fin.le_last (coordinate i m))
        linarith
    exact Finset.sum_pos (fun j _ ↦ hspos j) Finset.univ_nonempty
  · exact fun i ↦ SectionThree.TerminalUnitaryChain.steps_le_one U h23 (T i) F hf hb' hp

/-- Lemma 3.5 for type D, using the bottom-layer transfers on the individual
unitary chains. The sum and step estimates are consequences of those transfers. -/
theorem lemma35_D_of_transfer {r : ℕ}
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
    {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
    {Q' : ProperThetaStableParabolic P B'} [Q'.ambientPair.Presentation]
    {C' : BottomLayerCartan D Q'} :
    letI : P.pairCoordinates.Presentation := Rₐ
    ∀ (U : BottomLayerInput C' Y) (h23 : Theorem23Statement P)
    {b : (U.selectedLevi h23).LeviForm}
    (T : ∀ i, SectionThree.TerminalUnitaryChain U h23 b (s i))
    (F : InvariantHermitianForm (P := P) Rₐ Y)
    (hf : F.Nondegenerate) (hb' : b.toForm.Nondegenerate)
    (hp : F.PositiveOnFirstNoncompactLevel D)
    (hc : ∀ i k, 0 < ((T i).datum.block k).content),
    (∀ β, 0 < Q.shiftedPairing lam β) ∧
      Nonempty (Y.obj ≅ (𝓛).obj W.obj) ∧ LeftWeaklyGoodAt ha Y Q hb := by
  intro U h23 b T F hf hb' hp hc
  letI : P.pairCoordinates.Presentation := Rₐ
  apply lemma35_D C Y W lam hs hw hχ hsub hkv S hfull a hdecr hnonzero hterminal
    size s coordinate hcoordinate hcover hsigned habs
  · intro i
    have hspos (j) : 0 < s i j := by
      refine SectionThree.TerminalUnitaryChain.positive_of_terminal U h23 (T i)
        F hf hb' hp (hc i) ?_ ?_ j
      · intro l hl
        have h := habs i l
        rw [hl, abs_zero] at h
        exact (hnonzero _).ne h
      · intro l m hlm
        rw [habs, habs]
        exact hterminal.trans_le (two_smallest_sum_le a hdecr _ _ ((hcoordinate i).ne hlm))
    exact Finset.sum_pos (fun j _ ↦ hspos j) Finset.univ_nonempty
  · exact fun i ↦ SectionThree.TerminalUnitaryChain.steps_le_one U h23 (T i) F hf hb' hp

end ClassicalSelection
end ClassicalFPP.ABPTV
