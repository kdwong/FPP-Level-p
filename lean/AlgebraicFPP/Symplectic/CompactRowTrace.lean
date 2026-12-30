import AlgebraicFPP.Symplectic.DualRootTrace
import ClassicalFPP.SectionFiveMinusculeRootCoordinates
import ClassicalFPP.SectionFiveQuaternionicCompactCartanComparison

/-! The compact radical trace for a single symplectic row. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive.Contents
open SymplecticSum

variable {n : ℕ} (c : Fin n → ℝ)
local notation "T" => minusculeCartan (I := Fin n)

def compactRow (Y : T) : ℂ :=
  ∑ γ : (T).root, if 0 < (γ.val (symplecticDiagonalParameter c)).re then γ.val Y else 0

theorem compactRow_zero (Y : T) (hY : minusculeCartanEquiv Y = 0) :
    compactRow c Y = 0 := by
  have hz : Y = 0 := minusculeCartanEquiv.injective (hY.trans (map_zero _).symm)
  simp [compactRow,hz]

theorem compactRow_single (hc : ∀ i, 0 < c i)
    (Y : T) (i : Fin n) (hY : minusculeCartanEquiv Y = Pi.single i 1) :
    compactRow c Y = traceEntry c i := by
  have hx (j : Fin n) : minusculeFullWeightBasis j Y = if j = i then 1 else 0 := by
    rw [minusculeFullWeightBasis_eval]
    change minusculeCartanEquiv Y j = _
    simp [hY,Pi.single_apply,eq_comm]
  have ha (j : Fin n) :
      minusculeFullWeightBasis j (symplecticDiagonalParameter c) = (c j : ℂ) := by
    rw [minusculeFullWeightBasis_eval]
    exact congrFun (symplecticDiagonalParameter_coordinates c) j
  exact dual_trace minusculeFullWeightBasis Y (symplecticDiagonalParameter c) i hx c hc ha
    (IsKilling.rootSystem (T)).root minuscule_rootSystem_range

end ClassicalFPP.SectionFive.Contents
