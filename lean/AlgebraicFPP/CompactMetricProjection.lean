import ClassicalFPP.RationalFirstLevel

/-! A variational criterion for the metric projection in the real
inner product attached to the compact Cartan. -/

noncomputable section
open LieAlgebra
namespace ClassicalFPP.CompactWeightData
variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair K g} (D : CompactWeightData P)
local notation "W" => Module.Dual ℂ D.h
local notation "B₀" => D.weightForm

theorem minimum_of_nonnegative_pairing (ν x y : W)
    (h : 0 ≤ B₀ (ν - x) (x - y)) :
    B₀ (ν - x) (ν - x) ≤ B₀ (ν - y) (ν - y) := by
  have hy : 0 ≤ B₀ (x - y) (x - y) := by
    by_cases he : x - y = 0
    · simp [he]
    exact (D.positive _ he).le
  have he : ν - y = (ν - x) + (x - y) := (sub_add_sub_cancel _ _ _).symm
  rw [he]
  simp only [map_add,LinearMap.add_apply]
  linarith [D.symmetric.eq (ν-x) (x-y)]

end ClassicalFPP.CompactWeightData
