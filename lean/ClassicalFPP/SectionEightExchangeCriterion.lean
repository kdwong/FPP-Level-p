import ClassicalFPP.SignedMatrixOpposite
import ClassicalFPP.SectionEightSplitSpectrum
import ClassicalFPP.SectionEightActiveLowerBlock
import ClassicalFPP.SectionEightDifferenceSupport

/-! The matrix criterion for a vector in the exchange parabolic to
belong to the minimal parabolic. -/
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
open SignedSpectrum
local notation "π" => C.project (F)
local notation "L" => C.defining
local notation "R" => C.axisResolution hd

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]

theorem active_axis_commutes : (F).axis * L (H) = L (H) * (F).axis := by
  have he := congrArg C.defining (C.axis_difference_commutes hd a b)
  rw [LieHom.map_lie,map_zero,Ring.lie_def,C.defining_axis_sum hd a b hab] at he
  exact sub_eq_zero.mp he

theorem active_lower_zero {Y : 𝔤} (h : (π Y).toBlocks₂₁ = 0) :
    (R).block (pos b) (pos a) (L Y) = 0 := by
  have he := (C.pair_grading hd a b).right (pos b)
  have hb := (C.pair_grading hd a b).left (pos a)
  have he' := (C.difference_grading hd a b).right (pos b)
  have hb' := (C.difference_grading hd a b).left (pos a)
  rw [C.defining_axis_sum hd a b hab] at he hb
  simp [pos,value,pairHeight,differenceHeight,Pi.single_apply,hab,hab.symm] at he hb he' hb'
  rw [← map_sub] at he' hb'
  exact (F).positive_lower he hb he' hb' (C.active_axis_commutes hd a b hab)
    (C.project_axis_difference hd a b hab) h

theorem active_dual_zero {Y : 𝔤} (h : (π Y).toBlocks₂₁ = 0) :
    (R).block (neg a) (neg b) (L Y) = 0 :=
  SignedSpectrum.opposite_zero (Active.exchange (Fin n)) Active.exchange_square
    (fun j ↦ L (C.splitAxis hd j)) (fun j ↦ C.defining_skew _) b a (L Y)
    (C.defining_skew _) (C.active_lower_zero hd a b hab h)

section Wall
variable {m : ℕ} (hd' : n = 2*(m+1)+δ) (i : Fin m)

/-- On the exchange parabolic only the lower active entry is left
to test. Its paired entry vanishes by skew-adjointness. -/
theorem exchange_lower (Y : 𝔤) (hy : Y ∈ C.exchangeParabolic hd' i)
    (h : (C.project (pairFrame hd' i.castSucc i.succ Fin.castSucc_lt_succ.ne) Y).toBlocks₂₁ = 0) :
    Y ∈ C.splitParabolic hd' :=
  C.split_of_exchange hd' i hy (C.active_lower_zero hd' i.castSucc i.succ Fin.castSucc_lt_succ.ne h)
    (C.active_dual_zero hd' i.castSucc i.succ Fin.castSucc_lt_succ.ne h)

end Wall
end ClassicalFPP.SectionEight.StarCoordinates
