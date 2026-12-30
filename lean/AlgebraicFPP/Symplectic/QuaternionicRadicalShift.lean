import AlgebraicFPP.Symplectic.QuaternionicCompactTrace
import AlgebraicFPP.Symplectic.QuaternionicFullTrace
import ClassicalFPP.SectionFiveQuaternionicBottomCartan
import ClassicalFPP.SectionFiveQuaternionicShiftedWeight
import AlgebraicFPP.Symplectic.NoncompactShiftCartan

/-! The determinant shift of the lowest compact type in the quaternionic Levi. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
open PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

open SymplecticSum

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "a" => coordinateBasis p q

local notation "C" => quaternionicContentBottomLayerCartan α β hα hβ i₀

theorem radical_shift (i : I) :
    (C).noncompactShift ((a₀) i) = traceEntry (c) i - rowTrace (c) i := by
  refine ((C).noncompactShift_cartan ((a₀) i)).trans ?_
  exact congrArg₂ (fun x y : ℂ ↦ x - y) (full_trace α β hα hβ i₀ i)
    (compact_trace α β hα hβ i)

theorem row_eval (i : I) :
    originalQuaternionicRowWeight p q α β ((a₀) i) =
    Sum.elim (fun j ↦ (α j : ℂ)) (fun j ↦ (β j : ℂ)) i := by
  rw [originalQuaternionicRowWeight,← originalQuaternionicCoordinateWeight_factors]
  exact congrFun (originalQuaternionicCoordinateWeight_coordinates p q
    (Sum.elim (fun j ↦ (α j : ℂ)) (fun j ↦ (β j : ℂ)))) i

theorem lowest_eval (ζ : Dual ℂ T)
    (hζ : originalQuaternionicRowWeight p q α β = ζ + (show Dual ℂ T from (C).noncompactShift)) (i : I) :
    ζ ((a₀) i) = Rows.compactWeight α β i := by
  refine add_right_cancel («b» := traceEntry (c) i - rowTrace (c) i) ?_
  calc
    ζ ((a₀) i) + (traceEntry (c) i - rowTrace (c) i) = ζ ((a₀) i) + (C).noncompactShift ((a₀) i) :=
      congrArg (ζ ((a₀) i) + ·) (radical_shift α β hα hβ i₀ i).symm
    _ = originalQuaternionicRowWeight p q α β ((a₀) i) :=
      (LinearMap.congr_fun hζ ((a₀) i)).symm
    _ = _ := (row_eval α β i).trans (shifted_weight α β i)

theorem centre_eq (i : I) :
    ((b).repr (Q).rhoU i).re = (c) i - Rows.centre α β ((c) i) := by
  rw [rho_repr]
  exact trace_centre α β i

end ClassicalFPP.SectionFive.Contents
