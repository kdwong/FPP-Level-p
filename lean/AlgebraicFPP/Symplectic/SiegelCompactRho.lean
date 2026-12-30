import AlgebraicFPP.Symplectic.CompactLeviRhoValue
import AlgebraicFPP.Symplectic.SiegelCompactTrace
import ClassicalFPP.SectionFiveQuaternionicSiegelBottomInput
import ClassicalFPP.SectionFiveQuaternionicUnitaryWeightComparison
import ClassicalFPP.SectionFiveQuaternionicShiftedWeight
import ClassicalFPP.CompactChamberHalfSum

/-! The compact half-sum for the two unitary factors in the Siegel Levi. -/

noncomputable section
open Langlands.HarishChandra Matrix ClassicalFPP.SectionFour

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct Classical

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
private local instance siegelBottomInputOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "T" => originalQuaternionicCompactCartan p q
local notation "E" => originalQuaternionicCartanEquiv p q
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "hK" => quaternionicCompactProductAlgebraicPointsSeparate p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : Module.Flat ℂ B := by
  letI : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
  exact Module.Flat.of_free
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "C" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "b" => originalQuaternionicCompactCartanBasis p q
local notation "z" => originalQuaternionicCompactWeightCoordinates p q
local notation "W" => quaternionicUnitaryCoordinateWeight p q

private theorem ambient_rho_coordinate (i : Fin p ⊕ Fin q) :
    (D).rho ((b) i) =
      Sum.elim (fun j : Fin p ↦ ((p - j.val : ℕ) : ℂ))
        (fun j : Fin q ↦ ((q - j.val : ℕ) : ℂ)) i := by
  rw [originalQuaternionicCompactWeightData_rho,← originalQuaternionicCoordinateWeight_factors]
  exact congrFun (originalQuaternionicCoordinateWeight_coordinates p q _) i

theorem siegel_compact_halfSum (i : Fin p ⊕ Fin q) :
    ((2 : ℕ) • (C).leviRhoCompact) ((b) i) =
      Sum.elim (fun j : Fin p ↦ (p : ℂ) - 1 - 2 * j.val)
        (fun j : Fin q ↦ (q : ℂ) - 1 - 2 * j.val) i := by
  refine ((C).twice_levi_rho_value ((b) i) _ _
    (ambient_rho_coordinate i) (Contents.siegel_compact_trace p q i)).trans ?_
  cases i with
  | inl j =>
    simp only [Sum.elim_inl,Nat.cast_sub j.isLt.le]
    ring
  | inr j =>
    simp only [Sum.elim_inr,Nat.cast_sub j.isLt.le]
    ring

local notation "ρL" => (show Module.Dual ℂ (T) from (2 : ℕ) • (C).leviRhoCompact)

theorem siegel_shifted_coordinates (μ : UnitaryWeight p q) :
    (z) ((W) μ + (ρL)) =
      Sum.elim (fun j : Fin p ↦ ((μ.top j + (p : ℝ) - 1 - 2 * j.val : ℝ) : ℂ))
        (fun j : Fin q ↦ ((μ.bottom j + (q : ℝ) - 1 - 2 * j.val : ℝ) : ℂ)) := by
  funext i
  let v := Sum.elim (fun j : Fin p ↦ (μ.top j : ℂ)) (fun j : Fin q ↦ (μ.bottom j : ℂ))
  refine (congrArg₂ (· + ·) (congrFun (originalQuaternionicCoordinateWeight_coordinates p q v) i)
    (siegel_compact_halfSum α β hα hβ i₀ i)).trans ?_
  unfold v
  cases i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> push_cast <;> ring

/-- The lowest-type norm on the Siegel Levi equals the unitary norm,
including for weights on the walls. -/
theorem siegel_lowest_cost (μ : UnitaryWeight p q) :
    (D).weightForm ((W) μ + (ρL))
      ((W) μ + (ρL)) = μ.cost := by
  refine (originalQuaternionicCompactCoordinateForm_apply p q
    ((W) μ + (ρL)) _).trans ?_
  rw [siegel_shifted_coordinates]
  simp only [dotProduct,Complex.add_re,Complex.re_sum,Fintype.sum_sum_type,Pi.star_apply,
    Complex.star_def,Sum.elim_inl,Sum.elim_inr,Complex.conj_ofReal,
    ← Complex.ofReal_mul,Complex.ofReal_re,UnitaryWeight.cost,pow_two]

end ClassicalFPP.SectionFive
