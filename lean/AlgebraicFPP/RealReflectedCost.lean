import AlgebraicFPP.RealOrthogonalMetric
import AlgebraicFPP.RealFullRho
import ClassicalFPP.SectionNineEvenSeries
import ClassicalFPP.CompactLowestTypeCost

/-! The two orientations of an even orthogonal type have the same Vogan norm. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.SectionNine.TypeBD.Matrices
open Rows TypeC
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {m : ℕ} (M : Matrices D (m+1) false)

/-- The last entry of the compact half-sum of positive roots vanishes
in type D. Negating the last coordinate therefore leaves the cost fixed. -/
theorem reflected_cost (hD : D.HasKillingNorm) (hm : 2 ≤ m+1)
    (μ : Fin (m+1) → ℕ) :
    D.cost (rowWeight (D := D) M.e (negative μ)) = D.cost (weight M.q (row μ)) := by
  let v : Fin (m+1) → ℝ := fun i ↦ (negative μ i : ℝ)
  have hw : rowWeight (D := D) M.e (negative μ) = weight M.q v := by
    ext Y
    rw [rowWeight,LinearMap.sum_apply,weight_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v,e]
  have hz : compactShift false (Fin.last m) = 0 := by
    simp [compactShift,planeOrder]
    <;> norm_num
  rw [hw, CompactWeightData.cost, CompactWeightData.cost, M.compact_shift,
    ← map_add, ← map_add, M.dot_product hD (Or.inl hm) _ _ (Fin.last m),
    M.dot_product hD (Or.inl hm) _ _ (Fin.last m)]
  apply congrArg (fun a : ℝ ↦ a * D.weightForm (M.x (Fin.last m)) (M.x (Fin.last m)))
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = Fin.last m
  · subst i
    change (v _ + _) * (v _ + _) = ((μ (Fin.last m) : ℝ) + _) * ((μ (Fin.last m) : ℝ) + _)
    simp [v, negative, hz]
  have h : v i = row μ i := by
    change v i = (μ i : ℝ)
    simp [v,negative,hi]
  simp only [Pi.add_apply,h]

variable {B V : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q) [AddCommGroup V] [Module ℂ V]

include C in
/-- If one orientation is lowest, every occurring constituent of the
same orthogonal type is lowest, including the opposite orientation. -/
theorem constituent_lowest (hD : D.HasKillingNorm) (hm : 2 ≤ m+1)
    {μ : Fin (m+1) → ℕ} {δ σ : CompactType A₀} {c : RationalRepresentation A₀ V}
    (hδ : D.IsHighestWeight δ (weight M.q (row μ))) (hl : D.IsLowest c δ)
    (hs : M.Constituent μ σ) (ho : σ.Occurs c) : D.IsLowest c σ := by
  obtain ⟨_,ν,hν,hmin⟩ := hl
  have h := C.compactType_highestWeight_eq δ ν _ hν hδ
  subst ν
  rcases hs with h|⟨_,h⟩
  · exact ⟨ho,_,h,hmin⟩
  refine ⟨ho,_,h,?_⟩
  intro τ ξ ht ht'
  rw [M.reflected_cost hD hm μ]
  exact hmin τ ξ ht ht'

end ClassicalFPP.SectionNine.TypeBD.Matrices
