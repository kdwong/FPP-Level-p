import ClassicalFPP.SectionEightAxisSign
import ClassicalFPP.SectionEightAxisExchange
import AlgebraicFPP.InvariantPermutations
import ClassicalFPP.EvenPowerSums

/-! Restriction to the split directions gives a symmetric polynomial in the squares. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "A₀" i:arg => C.splitAxis hd i
open ABPTV
variable {d : ℕ} (f : Module.Dual ℂ (Sym[ℂ]^d (ℂ ⊗[ℝ] g)))
  (hf : ∀ D, InvariantAt f (P.inclusion D))
local notation "φ" => C.axisSection hd

include hf in
private theorem invariant_compact (Y : P.k) : InvariantAt f Y.val := by
  have hy : Y.val ∈ P.inclusion.range := by
    rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact Y.property
  obtain ⟨D,hD⟩ := hy
  exact hD ▸ hf D

include hf in
theorem axis_sign_invariant (i : Fin r) (x : Fin r → ℂ) :
    diagonalValue f ((φ) (PowerSums.flipAt i x)) = diagonalValue f ((φ) x) := by
  obtain ⟨Y,hY,hZ⟩ := C.axis_sign hd i
  let B := LieAlgebra.ad ℂ (𝔤) Y.val
  apply (invariant_compact f hf Y).half_turn
  · change B ((φ) x + (φ) (PowerSums.flipAt i x)) = 0
    rw [← map_add,axisSection_apply,map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul,Pi.add_apply,PowerSums.flipAt]
    by_cases hj : j = i
    · rw [if_pos hj,add_neg_cancel,zero_smul]
    rw [show B (A₀ j) = 0 from hZ j hj,smul_zero]
  change B (B ((φ) x - (φ) (PowerSums.flipAt i x))) = _
  rw [← map_sub,axisSection_apply,map_sum,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul,map_smul]
  by_cases hj : j = i
  · subst j
    rw [show B (B (A₀ i)) = -(A₀ i) from hY,smul_neg]
  rw [Pi.sub_apply,PowerSums.flipAt,if_neg hj,sub_self,zero_smul,zero_smul,neg_zero]

include hf in
theorem axis_permutation_invariant (σ : Equiv.Perm (Fin r)) (x : Fin r → ℂ) :
    diagonalValue f ((φ) (x ∘ σ)) = diagonalValue f ((φ) x) := by
  refine diagonal_permutations f (C.splitAxis hd) ?_ σ x
  intro i j hij
  obtain ⟨Y,hY,hD,hZ⟩ := C.axis_exchange hd i j hij
  refine ⟨Y.val,invariant_compact f hf Y,?_,?_⟩
  · intro a
    by_cases hi : a = i
    · rw [hi,Equiv.swap_apply_left,hY]
    by_cases hj : a = j
    · rw [hj,Equiv.swap_apply_right,add_comm,hY]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj,LieRing.lie_add,hZ a hi hj,add_zero]
  intro a
  by_cases hi : a = i
  · rw [hi,Equiv.swap_apply_left,hD]
  by_cases hj : a = j
  · have hn (V : 𝔤) : ⁅Y.val,-V⁆ = -⁅Y.val,V⁆ := map_neg (LieAlgebra.ad ℂ (𝔤) Y.val) V
    rw [hj,Equiv.swap_apply_right,← neg_sub (A₀ i) (A₀ j),hn,hn,hD]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,sub_self,lie_zero,lie_zero,neg_zero]

include hf in
theorem axis_even_power_sums :
    (fun x ↦ diagonalValue f ((φ) x)) ∈
      Algebra.adjoin ℂ (Set.range (fun m : ℕ ↦ PowerSums.power (ι := Fin r) (2*m))) :=
  PowerSums.signed_mem_adjoin (polynomial_diagonal (φ) f)
    (C.axis_sign_invariant hd f hf) (C.axis_permutation_invariant hd f hf)

end ClassicalFPP.SectionEight.StarCoordinates
