import ClassicalFPP.SectionEightTerminalGrading
import ClassicalFPP.SectionEightTerminalRow
import ClassicalFPP.SectionEightResidualTrace
import ClassicalFPP.SectionEightExchangeExponent
import ClassicalFPP.SectionEightAxialTrace
import ClassicalFPP.SectionEightSignedOrder
import ClassicalFPP.ComplexRankOneCharacter

/-! The complementary exponent and the half-sum at the last plane. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)

open Signed

variable (hd : n = 2*(r+1)+δ)
local notation "j₀" => Fin.last r
local notation "a" => planeFirst hd (j₀)
local notation "b" => planeSecond hd (j₀)
local notation "E" => C.splitPositive hd (j₀)
local notation "F" => C.splitNegative hd (j₀)
local notation "T" => ((C.splitCoroot hd (j₀) : P.k) : 𝔤)
local notation "W" => C.splitAxis hd (j₀)
local notation "I₀" => Fin 2 × Fin δ
local notation "E₁" i:arg => C.positivePlane (firstIndex hd i) (extraIndex hd i)
local notation "F₁" i:arg => C.negativePlane (firstIndex hd i) (extraIndex hd i)
local notation "R₀" => C.terminalRow hd
local notation "H₀" j:arg => ((C.splitCoroot hd j : P.k) : 𝔤)
local notation "A₀" j:arg => C.splitAxis hd j
local notation "S₀" => C.blockElement hd terminalHeight
local notation "S" => C.splitElement hd

local notation "I" => Fin (r+1)
variable (x : Fin (r+1) → ℝ) (t : ℝ)

/-- The sum over the preceding planes, together with the complementary
determinant character on the last two or three coordinates. -/
def precedingExponent : Module.Dual ℂ (𝔤) :=
  (∑ j : Fin r, ((2 * x j.castSucc + 4 * ((r:ℝ)-j.val) + 1 + 2 * δ : ℝ) : ℂ) •
    ((LinearMap.proj j.castSucc).comp (C.axial hd))) + C.residualTrace (shortened hd) (t:ℂ)

theorem precedingExponent_apply (Y : 𝔤) :
    C.precedingExponent hd x t Y =
      (∑ j : Fin r, ((2 * x j.castSucc + 4 * ((r:ℝ)-j.val) + 1 + 2 * δ : ℝ) : ℂ) *
        C.axial hd Y j.castSucc) + C.residualTrace (shortened hd) (t:ℂ) Y := by
  rw [precedingExponent,LinearMap.add_apply,LinearMap.sum_apply]
  rfl

theorem precedingExponent_change :
    C.precedingExponent hd (lastChange x) t = C.precedingExponent hd x t := by
  apply LinearMap.ext
  intro Y
  rw [C.precedingExponent_apply,C.precedingExponent_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [lastChange,if_neg j.castSucc_ne_last]

theorem preceding_residual : C.residualElement hd = C.residualElement (shortened hd) - T := by
  rw [residualElement,residualElement,Fin.sum_univ_castSucc,← sub_sub]
  rfl

theorem preceding_trace (Y : 𝔤) :
    C.residualTrace hd (t:ℂ) Y = C.residualTrace (shortened hd) (t:ℂ) Y -
      (t:ℂ) * C.rowForm T Y := by
  rw [residualTrace,residualTrace,C.preceding_residual,map_sub,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,smul_eq_mul,C.rowForm_apply]
  ring

theorem terminal_form (Y : 𝔤) :
    C.rowForm E Y + C.rowForm F Y = 2 * C.axial hd Y j₀ := by
  rw [C.rowForm_apply,C.rowForm_apply,C.axial_apply,splitAxis,map_add,LinearMap.add_apply]
  ring

/-- The terminal multiplicity is $1+2δ$. Thus the ordinary half-density
on this plane is exactly the shift in the complex rank-one integral. -/
theorem terminal_exponent (Y : 𝔤) :
    (R₀).exponent (C.precedingExponent hd x t) t (x j₀) Y =
    splitExponent δ x (C.axial hd Y) + C.residualTrace hd (t:ℂ) Y := by
  rw [ComplexRankOne.exponent,C.terminal_coroot,C.precedingExponent_apply,
    splitExponent,Fin.sum_univ_castSucc,C.preceding_trace]
  change (_ : ℂ) + _ * (C.rowForm E Y + C.rowForm F Y) - (t:ℂ) * C.rowForm T Y = _
  rw [C.terminal_form,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fin.val_last]
  simp only [Fin.val_castSucc]
  push_cast
  ring

theorem terminal_exponent_change (Y : 𝔤) :
    (R₀).exponent (C.precedingExponent hd x t) t (-x j₀) Y =
    splitExponent δ (lastChange x) (C.axial hd Y) + C.residualTrace hd (t:ℂ) Y := by
  rw [← C.terminal_exponent,C.precedingExponent_change,
    show lastChange x j₀ = -x j₀ by simp [lastChange]]

end ClassicalFPP.SectionEight.StarCoordinates
