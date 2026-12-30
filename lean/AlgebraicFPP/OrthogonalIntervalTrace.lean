import AlgebraicFPP.OrthogonalRadicalLevel
import AlgebraicFPP.OrthogonalIntervalCount

/-! Translation of the infinitesimal character on a unitary component
by the half-sum of the ambient orthogonal nilradical. -/

noncomputable section
open scoped Classical TensorProduct
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix

variable {a b ε δ p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "G₀" => planeGrade α β ε δ t
local notation "S₀" => planeSite α β ε δ

namespace PositiveInterval

variable {R : GradedRows α β ε δ t z p q} (U : PositiveInterval α β ε δ t R.top R.bottom)

variable {A g B : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  (e : Basis (FullIndex a b ε δ) ℂ (Dual ℂ Q.C.h))
  (he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin ((ε + δ) % 2)) e)
  (hg : ∀ i, (e i Q.grading).re = U.fullGrade i)
  (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)

include he hg hε hδ hα hβ

/-- All the selected coordinates have the same coefficient of the
radical half-sum, for either parity of each signature index. -/
theorem rhoU_coordinate (j : Fin p ⊕ Fin q) :
    e.repr Q.rhoU (R.fullIndex j) = (U.halfTrace : ℂ) := by
  have h := positive_radical_level _ e he U.fullGrade hg _ zero_lt_one
    (U.fullGrade_one hα hβ j)
  rw [two_smul,map_add,Finsupp.add_apply,levelTrace,U.fullGrade_below,
    U.fullGrade_card hα hβ] at h
  have hax := axes_parity ε δ hε hδ
  unfold halfTrace
  push_cast at h hax ⊢
  linear_combination (h + hax) / 2

/-- The central character of a translated unitary component gives
the multiplicities at each ambient block, with its spectral shift. -/
theorem block_spectrum (hz : 0 < z) (hne : ∃ i, (G₀) i = z)
    {d : UnitaryBlockDatum p q} (hd : d.IsValid) (u : ℝ) (η : Dual ℂ Q.C.h)
    (hm : R.Matches d (U.siteOffset u))
    (hη : d.LabelledCharacter (fun j ↦ (e.repr η (R.fullIndex j)).re + u))
    (k : Fin d.length) :
    BlockSpectrum (fullPlaneContent α β ε δ t) (fun i ↦ (e.repr (η + Q.rhoU) i).re)
      (d.block k) (R.shift (U.siteOffset u)) := by
  apply hm.spectrum hα hβ hz hd
  have heq : (fun j ↦ (e.repr (η + Q.rhoU) (R.fullIndex j)).re + R.shift (U.siteOffset u)) =
      (fun j ↦ (e.repr η (R.fullIndex j)).re + u) := by
    funext j
    rw [map_add,Finsupp.add_apply,U.rhoU_coordinate e he hg hε hδ hα hβ,
      Complex.add_re,Complex.ofReal_re,U.spectral_shift hne]
    ring
  rwa [heq]

end PositiveInterval
end ClassicalFPP.SectionSix
