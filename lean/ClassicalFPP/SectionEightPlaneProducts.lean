import ClassicalFPP.SectionEightPlaneFunctionals
import ClassicalFPP.PairedMatrixProducts

/-! Products of the two off-diagonal directions in the defining representation. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "R" => orthogonalPairingRootVector (opposite (n := n)) opposite_twice
local notation "E" i:arg => C.defining (C.splitPositive hd i)
local notation "F" i:arg => C.defining (C.splitNegative hd i)
local notation "A₀" i:arg => C.defining (C.splitAxis hd i)

theorem splitPositive_matrix (i : Fin r) :
    E i = (R (.inl (planeFirst hd i)) (.inr (planeSecond hd i))).val := by
  change (C.phi (C.splitPositive hd i)).val = _
  rw [splitPositive,positivePlane,C.phi.apply_symm_apply]

theorem splitNegative_matrix (i : Fin r) :
    F i = (R (.inr (planeSecond hd i)) (.inl (planeFirst hd i))).val := by
  change (C.phi (C.splitNegative hd i)).val = _
  rw [splitNegative,negativePlane,C.phi.apply_symm_apply]

theorem positive_product (i j : Fin r) : E i * E j = 0 := by
  rw [C.splitPositive_matrix,C.splitPositive_matrix]
  apply paired_product_zero <;> simp [opposite]

theorem negative_product (i j : Fin r) : F i * F j = 0 := by
  rw [C.splitNegative_matrix,C.splitNegative_matrix]
  apply paired_product_zero <;> simp [opposite]

private theorem separated (i j : Fin r) (h : i ≠ j) :
    planeFirst hd i ≠ planeFirst hd j ∧ planeFirst hd i ≠ planeSecond hd j ∧
    planeSecond hd i ≠ planeFirst hd j ∧ planeSecond hd i ≠ planeSecond hd j := by
  have ht : i.val ≠ j.val := fun he ↦ h (Fin.ext he)
  simp only [Ne,Fin.ext_iff,planeFirst,planeSecond]
  omega

theorem positive_product_other (i j : Fin r) (h : i ≠ j) : E i * F j = 0 := by
  rw [C.splitPositive_matrix,C.splitNegative_matrix]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := separated hd i j h
  apply paired_product_zero <;> simp [opposite,h₁,h₂,h₃,h₄]

theorem negative_product_other (i j : Fin r) (h : i ≠ j) : F i * E j = 0 := by
  rw [C.splitNegative_matrix,C.splitPositive_matrix]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := separated hd i j h
  apply paired_product_zero <;> simp [opposite,h₁,h₂,h₃,h₄]

theorem positive_negative_triple (i : Fin r) : E i * F i * E i = E i := by
  rw [C.splitPositive_matrix,C.splitNegative_matrix]
  exact paired_opposite_triple _ _ _ _ (by simp [opposite,(planeFirst_ne_planeSecond hd i).symm])

theorem negative_positive_triple (i : Fin r) : F i * E i * F i = F i := by
  rw [C.splitPositive_matrix,C.splitNegative_matrix]
  exact paired_opposite_triple _ _ _ _ (by simp [opposite,planeFirst_ne_planeSecond hd i])

theorem positive_negative_trace (i : Fin r) : (E i * F i).trace = 2 := by
  rw [C.splitPositive_matrix,C.splitNegative_matrix]
  exact paired_opposite_trace _ _ _ _ (by simp [opposite,(planeFirst_ne_planeSecond hd i).symm])

theorem positive_axis_other (i j : Fin r) (h : j ≠ i) : E i * A₀ j = 0 := by
  rw [splitAxis,map_add,Matrix.mul_add,C.positive_product,C.positive_product_other hd i j h.symm,
    add_zero]

theorem negative_axis_other (i j : Fin r) (h : j ≠ i) : F i * A₀ j = 0 := by
  rw [splitAxis,map_add,Matrix.mul_add,C.negative_product,C.negative_product_other hd i j h.symm,
    add_zero]

end ClassicalFPP.SectionEight.StarCoordinates
