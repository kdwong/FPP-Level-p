import ClassicalFPP.SectionEightCompactDiagonalNorm
import ClassicalFPP.SectionEightLowest

/-! Comparison of compact costs in the two parity classes. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "o₀" => opposite (n := n)
local notation "M" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (o₀))
local notation "E" i:arg => ((C.axes i).val.val : 𝔤)
local notation "B" => killingForm ℂ (𝔤)

theorem compact_cost (hD : D.HasKillingNorm) (o : Fin n) :
    ∃ a : ℝ, 0 < a ∧ ∀ m : Fin n → ℤ, Antitone m → (∀ i j, m i % 2 = m j % 2) →
      D.cost (C.weight m) = a * (shiftedNorm m : ℝ) := by
  obtain ⟨a,ha,h⟩ := C.compact_norm_coordinates hD o
  refine ⟨a,ha,fun m hm hp ↦ ?_⟩
  rw [CompactWeightData.cost,C.shifted_weight hm hp,h,shiftedNorm,Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_pow]
  have he : (Sites.ofWeight m hm hp).val i = m i + compactShift i := by
    change m i + 2*(n : ℤ) - 2 - 4*i.val = m i + compactShift i
    unfold compactShift
    omega
  rw [he]

theorem determinant_cost (hD : D.HasKillingNorm) (o : Fin n)
    {t : ℤ} (ht : -1 ≤ t ∧ t ≤ 1) {m : Fin n → ℤ} (hm : Antitone m)
    (hp : ∀ i, m i % 2 = t % 2) :
    D.cost (C.weight (fun _ ↦ t)) ≤ D.cost (C.weight m) := by
  obtain ⟨a,ha,h⟩ := C.compact_cost hD o
  rw [h _ (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl),
    h m hm (fun i j ↦ (hp i).trans (hp j).symm)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast lowest_character hm ht hp) ha.le

end StarCoordinates

end ClassicalFPP.SectionEight
