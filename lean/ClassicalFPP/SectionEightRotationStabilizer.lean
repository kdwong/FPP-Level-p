import ClassicalFPP.SectionEightActiveAxes
import ClassicalFPP.SectionEightRotationSupport
import ClassicalFPP.SectionEightBlockStabilizer
import ClassicalFPP.SectionEightWallHeights

/-! The four rotations belong to the compact stabilizer of the wall. -/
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
open RationalComodule
open SectionSix Active
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix J J ℂ
local notation "θ" => complexificationLieEquiv P.theta
variable (a b : Fin r) (hab : a ≠ b)
local notation "F" => pairFrame hd a b hab
local notation "E₀" => C.splitPositive hd a + C.splitPositive hd b
local notation "F₀" => C.splitNegative hd a + C.splitNegative hd b
local notation "A₀" => C.splitAxis hd a + C.splitAxis hd b
local notation "H" => C.splitAxis hd a - C.splitAxis hd b
local notation "T₀" => ((C.splitCoroot hd a : P.k) : 𝔤) + ((C.splitCoroot hd b : P.k) : 𝔤)
local notation "D₀" i:arg => ((C.rotation (F) i : P.k) : 𝔤)

theorem rotation_commutes (i : Fin 4) : ⁅A₀,D₀ i⁆ = 0 := by
  apply C.defining_injective
  rw [LieHom.map_lie,map_zero,C.defining_axis_sum hd a b hab,C.defining_rotation,
    Ring.lie_def,sub_eq_zero]
  exact (F).compact_commutes (turn_skew i)

theorem rotation_spectator (i : Fin 4) (j : Fin r) (ha : j ≠ a) (hb : j ≠ b) :
    ⁅C.splitAxis hd j,D₀ i⁆ = 0 := by
  let Y := C.defining (C.splitAxis hd j)
  have hl : (F).axis * Y = 0 := by
    rw [← C.defining_axis_sum hd a b hab,map_add,Matrix.add_mul]
    unfold Y
    rw [C.splitAxis_disjoint hd a j ha,C.splitAxis_disjoint hd b j hb,zero_add]
  have hr : Y * (F).axis = 0 := by
    rw [← C.defining_axis_sum hd a b hab,map_add,Matrix.mul_add]
    unfold Y
    rw [C.splitAxis_disjoint hd j a ha.symm,C.splitAxis_disjoint hd j b hb.symm,zero_add]
  obtain ⟨h₁,h₂⟩ := (F).turn_disjoint i Y hl hr
  apply C.defining_injective
  rw [LieHom.map_lie,map_zero,C.defining_rotation,Ring.lie_def]
  exact sub_eq_zero.mpr (h₂.trans h₁.symm)

theorem rotation_centralizes (i : Fin 4) (d : Fin r → ℝ) (h : d a = d b) :
    ⁅C.blockElement hd d,D₀ i⁆ = 0 := by
  have hs (z : ℂ) (X : 𝔤) : ⁅z • X,D₀ i⁆ = z • ⁅X,D₀ i⁆ := smul_lie z X _
  rw [blockElement,sum_lie,← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    Finset.sum_eq_single b]
  · rw [hs,hs,h,← smul_add,← add_lie (C.splitAxis hd a) (C.splitAxis hd b) (D₀ i),
      C.rotation_commutes hd a b hab,
      smul_zero]
  · intro j hj h'
    rw [hs,C.rotation_spectator hd a b hab i j (Finset.mem_erase.mp hj).1 h',smul_zero]
  exact fun h' ↦ (h' (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩)).elim

theorem exchange_rotation (hd' : n = 2*(r+1)+δ) (j : Fin r) (i : Fin 4) :
    ⁅C.blockElement hd' (exchangeHeight j),
      (C.rotation (pairFrame hd' j.castSucc j.succ Fin.castSucc_lt_succ.ne) i).val⁆ = 0 :=
  C.rotation_centralizes hd' _ _ Fin.castSucc_lt_succ.ne i _ (exchangeHeight_equal j)

end ClassicalFPP.SectionEight.StarCoordinates
