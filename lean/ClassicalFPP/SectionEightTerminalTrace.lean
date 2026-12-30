import ClassicalFPP.SectionEightPlaneProducts
import ClassicalFPP.DualTraceFamilies

/-! The invariant pairing for the two terminal rows. -/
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

/-- Half the trace in the defining representation. -/
def rowForm : (𝔤) →ₗ[ℂ] (𝔤) →ₗ[ℂ] ℂ := (1/2:ℂ) • tracePair L

theorem rowForm_apply (X Y : 𝔤) : C.rowForm X Y = (1/2:ℂ)*tracePair L X Y := rfl

theorem rowForm_symm (X Y : 𝔤) : C.rowForm X Y = C.rowForm Y X := by
  rw [C.rowForm_apply,C.rowForm_apply,tracePair_symm]

theorem rowForm_invariant (X Y Z : 𝔤) :
    C.rowForm X ⁅Y,Z⁆ = C.rowForm ⁅X,Y⁆ Z := by
  rw [C.rowForm_apply,C.rowForm_apply,tracePair_symm L X,tracePair_bracket,
    ← lie_skew Y X,map_neg,LinearMap.neg_apply,neg_neg]

theorem rowForm_negative (i j : Fin n) (X : 𝔤) :
    C.rowForm (C.negativePlane i j) X = L X (.inl i) (.inr j) := by
  change (1/2:ℂ) * ((C.phi (C.negativePlane i j)).val * (C.phi X).val).trace =
    (C.phi X).val (.inl i) (.inr j)
  rw [negativePlane,C.phi.apply_symm_apply,paired_trace_entry]
  ring

theorem rowForm_positive (i j : Fin n) (X : 𝔤) :
    C.rowForm (C.positivePlane i j) X = L X (.inr j) (.inl i) := by
  change (1/2:ℂ) * ((C.phi (C.positivePlane i j)).val * (C.phi X).val).trace =
    (C.phi X).val (.inr j) (.inl i)
  rw [positivePlane,C.phi.apply_symm_apply,paired_trace_entry]
  ring

theorem positive_entry (i j k l : Fin n) :
    L (C.positivePlane i j) (.inl k) (.inr l) =
      (if i = k ∧ j = l then 1 else 0) - (if j = k ∧ i = l then 1 else 0) := by
  change (C.phi (C.positivePlane i j)).val (.inl k) (.inr l) = _
  rw [positivePlane,C.phi.apply_symm_apply]
  change (Matrix.single (.inl i) (.inr j) (1:ℂ) - Matrix.single (.inl j) (.inr i) 1 :
    Matrix J J ℂ) (.inl k) (.inr l) = _
  simp [Matrix.single_apply,eq_comm]

theorem negative_entry (i j k l : Fin n) :
    L (C.negativePlane i j) (.inr l) (.inl k) =
      (if i = k ∧ j = l then 1 else 0) - (if j = k ∧ i = l then 1 else 0) := by
  change (C.phi (C.negativePlane i j)).val (.inr l) (.inl k) = _
  rw [negativePlane,C.phi.apply_symm_apply]
  change (Matrix.single (.inr j) (.inl i) (1:ℂ) - Matrix.single (.inr i) (.inl j) 1 :
    Matrix J J ℂ) (.inr l) (.inl k) = _
  simp [Matrix.single_apply,eq_comm,and_comm]

theorem rowForm_dual (i j k l : Fin n) :
    C.rowForm (C.positivePlane i j) (C.negativePlane k l) =
      (if i = k ∧ j = l then 1 else 0) - (if j = k ∧ i = l then 1 else 0) := by
  rw [C.rowForm_symm,C.rowForm_negative,C.positive_entry]

end ClassicalFPP.SectionEight.StarCoordinates
