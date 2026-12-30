import AlgebraicFPP.Symplectic.ChamberRankBound
import AlgebraicFPP.Symplectic.ChamberEndCartan
import AlgebraicFPP.Symplectic.ChamberTensorTangent
import ClassicalFPP.SectionFiveQuaternionicTotalWeights

/-! The sum of the two compact degrees bounds the signed degree of the
negative line in every residual rank. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing


variable {n m : ℕ} (lam : Weight (n + 1)) (σ : Fin (n + 1) ⊕ Fin (n + 1))
  (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra (n + 1 + m)))
  (detectingNegative : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
  (detectingPositiveRow : Weight (n + 1 + m)) (detectingNegativeRow : Weight (n + 1))
  (hDetectingPositiveDegree : (∑ i, detectingPositiveRow i) = 1)
  (hDetectingNegativeCast : ∀ i : Fin (n + 1), (detectingNegativeRow i : ℤ) = minusculeShift lam σ i)
  (hDetectingPositiveHighest : OriginalCompactFactorHighest (n + 1 + m) detectingPositive
    (minusculeRowWeight (fun i ↦ (detectingPositiveRow i : ℂ))))
  (hDetectingNegativeHighest : OriginalCompactFactorHighest (n + 1) detectingNegative
    (minusculeRowWeight (fun i ↦ (detectingNegativeRow i : ℂ))))

local notation "s" => n + 1
local notation "D" => detectingTensorAction detectingPositive detectingNegative
local notation "C" => endComplementPair m
local notation "A" => endLocalTotalPair m

include hDetectingPositiveDegree hDetectingPositiveHighest hDetectingNegativeHighest

theorem hEndTotalDegreeBound (a : QuaternionicOrdinaryChamber s)
    (d b : ℕ)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))
    (hw : w ≠ 0)
    (hlocal : (D) ((A) a) w = (d : ℂ) • w)
    (hrest : (D) ((C) a) w = (b : ℂ) • w) :
    d + b ≤ 1 + ∑ j, detectingNegativeRow j := by
  let H₁ := (minusculeDiagonal (fun _ : Fin (s + m) ↦ (1 : ℂ))).val
  let H₂ := (minusculeDiagonal (fun _ : Fin s ↦ (1 : ℂ))).val
  have hsum : (A) a + (C) a = (H₁, H₂) := sub_add_cancel _ _
  have hweight : (D) (H₁, H₂) w = ((d + b : ℕ) : ℂ) • w := by
    exact add_cartan_degrees (D) (u := w) (d := d) (b := b)
      hsum.symm hlocal hrest
  obtain ⟨hA,hAbound⟩ := Chamber.total_spectrum detectingPositive detectingPositiveRow
    (by omega) hDetectingPositiveHighest
  obtain ⟨hB,hBbound⟩ := Chamber.total_spectrum detectingNegative detectingNegativeRow
    (by omega) hDetectingNegativeHighest
  have hb := tensor_sum_eigenvalue_realPart_le
    (quaternionicCompactMatrixAction (s + m) detectingPositive.action H₁)
    (quaternionicCompactMatrixAction s detectingNegative.action H₂)
    (∑ j, (detectingPositiveRow j : ℝ)) (∑ j, (detectingNegativeRow j : ℝ))
    hA hB hAbound hBbound ((d + b : ℕ) : ℂ) w hw hweight
  have hr : ((d + b : ℕ) : ℝ) ≤
      (((∑ j, detectingPositiveRow j) + (∑ j, detectingNegativeRow j) : ℕ) : ℝ) := by
    simpa only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_sum] using hb
  rw [hDetectingPositiveDegree] at hr
  exact_mod_cast hr

include hDetectingNegativeCast

theorem hEndLocalSignedDegreeBound (a : QuaternionicOrdinaryChamber s) (d : ℕ)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))
    (hw : w ≠ 0)
    (hlocal : (D) ((A) a) w = (d : ℂ) • w)
    (hrest : (D) ((C) a) w =
      ((∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j : ℕ) : ℂ) • w) :
    (d : ℤ) ≤ (quaternionicChamberDegrees a lam 0 : ℤ) + minusculeShiftDegree σ + 1 := by
  have hd := hEndTotalDegreeBound detectingPositive detectingNegative detectingPositiveRow detectingNegativeRow
    hDetectingPositiveDegree hDetectingPositiveHighest hDetectingNegativeHighest a d
    (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j) w hw hlocal hrest
  have hnegative : ((∑ j, detectingNegativeRow j : ℕ) : ℤ) =
      ((∑ j, lam j : ℕ) : ℤ) + minusculeShiftDegree σ := by
    rw [Nat.cast_sum]
    simp_rw [hDetectingNegativeCast]
    exact minusculeShift_sum lam σ
  have hrow : (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j) +
      lam (a.1.symm 0) = ∑ j, lam j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hz : (d : ℤ) +
      ((∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j : ℕ) : ℤ) ≤
        1 + ((∑ j, detectingNegativeRow j : ℕ) : ℤ) := by exact_mod_cast hd
  rw [hnegative] at hz
  change (d : ℤ) ≤ (lam (a.1.symm 0) : ℤ) + minusculeShiftDegree σ + 1
  have hrowZ : ((∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j : ℕ) : ℤ) +
      (lam (a.1.symm 0) : ℤ) = ((∑ j, lam j : ℕ) : ℤ) := by exact_mod_cast hrow
  omega

theorem hEndNegativeDegreeBound (a : QuaternionicOrdinaryChamber s) (r : ℕ)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))
    (hw : w ≠ 0)
    (hlocal : (D) ((A) a) w = ((1 + r : ℕ) : ℂ) • w)
    (hrest : (D) ((C) a) w =
      ((∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j : ℕ) : ℂ) • w) :
    (r : ℤ) ≤ (quaternionicChamberDegrees a lam 0 : ℤ) + minusculeShiftDegree σ := by
  have h := hEndLocalSignedDegreeBound lam σ detectingPositive detectingNegative detectingPositiveRow detectingNegativeRow
    hDetectingPositiveDegree hDetectingNegativeCast hDetectingPositiveHighest hDetectingNegativeHighest a (1 + r) w hw hlocal hrest
  push_cast at h
  omega

end ClassicalFPP.SectionFive.Chamber
