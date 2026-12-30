import ClassicalFPP.SectionEightScalarElement
import ClassicalFPP.SectionEightDiagonalTests
import ClassicalFPP.SectionEightExteriorDirections
import ClassicalFPP.SectionEightPlaneCayley

/-! Diagonal directions of the compact centralizer and their weights
on the two exterior squares. -/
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
local notation "I" => Index r δ

/-- The traceless diagonal on the $i$-th plane. -/
def planeTest (hd : n = 2*r + δ) (i : Fin r) : D.h :=
  C.coords.symm (test i ∘ (numbering hd).symm)

theorem planeTest_coord (i : Fin r) (a : I) :
    C.coords (C.planeTest hd i) (numbering hd a) = test i a := by
  rw [planeTest,C.coords.apply_symm_apply,Function.comp_apply,Equiv.symm_apply_apply]

theorem planeTest_sum (i j : Fin r) :
    C.coords (C.planeTest hd i) (planeFirst hd j) +
      C.coords (C.planeTest hd i) (planeSecond hd j) = 0 := by
  rw [← numbering_first,← numbering_second,C.planeTest_coord,C.planeTest_coord]
  by_cases h : j = i <;> simp [test,axis,h]

theorem planeTest_centralizes (i : Fin r) :
    ⁅C.splitElement hd,((C.planeTest hd i : P.k) : 𝔤)⁆ = 0 := by
  rw [← lie_skew,splitElement,lie_sum]
  have he (j : Fin r) : ⁅((C.planeTest hd i : P.k) : 𝔤),C.splitAxis hd j⁆ = 0 := by
    obtain ⟨h₁,h₂⟩ := C.plane_weights (planeFirst hd j) (planeSecond hd j) (C.planeTest hd i)
    rw [splitAxis,splitPositive,splitNegative,LieRing.lie_add,h₁,h₂,C.planeTest_sum,
      neg_zero,zero_smul,zero_smul,zero_add]
  simp only [lie_smul,he,smul_zero,Finset.sum_const_zero,neg_zero]

theorem direction_weight (ε : ℝ) (hs : ε = 1 ∨ ε = -1) (a b : I) (H : D.h) :
    ⁅((H : P.k) : 𝔤),C.exteriorDirection hd ε (basic a b)⁆ =
      ((ε : ℂ) * (C.coords H (numbering hd a) + C.coords H (numbering hd b))) •
        C.exteriorDirection hd ε (basic a b) := by
  rcases hs with rfl|rfl
  · rw [C.exteriorDirection_pos,relabel_basic,C.offDiagonal_positive,Complex.ofReal_one,one_mul]
    exact (C.plane_weights _ _ H).1
  rw [C.exteriorDirection_neg,relabel_basic,C.offDiagonal_negative,
    Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
  exact (C.plane_weights _ _ H).2

theorem test_weight (ε : ℝ) (hs : ε = 1 ∨ ε = -1) (a b : I) (i : Fin r) :
    ⁅((C.planeTest hd i : P.k) : 𝔤),C.exteriorDirection hd ε (basic a b)⁆ =
      ((ε : ℂ) * (test i a + test i b)) • C.exteriorDirection hd ε (basic a b) := by
  rw [C.direction_weight hd ε hs,C.planeTest_coord,C.planeTest_coord]

end ClassicalFPP.SectionEight.StarCoordinates
