import ClassicalFPP.SectionFourOrdinaryPlanePositiveSystem

/-! Refinement of the ordinary parabolic by independent plane orientations. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "h" => centralCommonCartan s hs
local notation "z" => centralCommonCartanCoordinates s hs
local notation:max "a" i:arg => centralOrdinaryPlaneAxis hs i

/-- On a paired plane, the Cartan element has coordinate difference $1$
in the chosen orientation. Its coordinates on unpaired axes vanish. -/
def centralOrdinaryPlaneOrientation (ε : Fin s → Bool) : h :=
  (z).symm (fun i ↦ if hi : i.val < s then if ε ⟨i.val, hi⟩ then 1 else -1 else 0)

theorem centralOrdinaryPlaneOrientation_difference (ε : Fin s → Bool) (q : Fin s) :
    z (centralOrdinaryPlaneOrientation hs ε) (a q) -
      z (centralOrdinaryPlaneOrientation hs ε) (a q).rev = if ε q then 1 else -1 := by
  have hq : (a q).val < s := q.isLt
  have hr := centralOrdinaryPlaneAxis_rev_not_lt hs q
  simp only [centralOrdinaryPlaneOrientation, LinearEquiv.apply_symm_apply,
    dif_pos hq, dif_neg hr, sub_zero]
  rfl

/-- Each independent choice of plane orientations extends to a regular
positive system whose positive root subalgebra lies in the very ordinary
parabolic that defines the inducing datum. -/
theorem centralOrdinary_exists_refined_positive_system
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (ε : Fin s → Bool) :
    ∃ H₀ : h, (∀ β : (h).root, (β.1 H₀).re ≠ 0) ∧
      positiveRootSubalgebra h H₀ ≤ J.data.outer.parabolicData.parabolic ∧
      ∀ β : (h).root, 0 < (β.1 H₀).re ↔
        0 < (β.1 J.ordinaryGrading).re ∨
        (β.1 J.ordinaryGrading).re = 0 ∧
          0 < (β.1 (centralOrdinaryPlaneOrientation hs ε)).re := by
  let Y : h := J.ordinaryGrading
  let Z := centralOrdinaryPlaneOrientation hs ε
  have hZ (β : (h).root) (hβ : (β.1 Y).re = 0) : (β.1 Z).re ≠ 0 := by
    obtain ⟨q, hq | hq⟩ := centralOrdinaryZeroRoot_plane_coordinates hs hpos η hη hlen hform J β hβ
    · have hd := (hq Z).trans (centralOrdinaryPlaneOrientation_difference hs ε q)
      rw [hd]
      cases ε q <;> norm_num
    · have hd : β.1 Z = -(if ε q then (1 : ℂ) else -1) := by
        calc
          β.1 Z = z Z (a q).rev - z Z (a q) := hq Z
          _ = -(z Z (a q) - z Z (a q).rev) := (neg_sub _ _).symm
          _ = _ := congrArg Neg.neg (centralOrdinaryPlaneOrientation_difference hs ε q)
      rw [hd]
      cases ε q <;> norm_num
  obtain ⟨e, _, hreg, hsign⟩ := PositiveCartan.exists_refining_positiveElement h Y Z hZ
  refine ⟨Y + (e : ℂ) • Z, hreg, ?_, hsign⟩
  rw [J.outer_parabolic]
  exact (PositiveCartan.refining_positiveRoot_inclusions h Y Z _ hsign).2

end ClassicalFPP.SectionFour
