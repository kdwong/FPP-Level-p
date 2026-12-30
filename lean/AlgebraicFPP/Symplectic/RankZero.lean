import AlgebraicFPP.Main

/-! The rank-zero assertion without induction hypotheses. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200

namespace ClassicalFPP
namespace ABPTV

theorem firstLevel_of_trivial_lie
    {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {P : CartanPair A g}
    (ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (D : CompactWeightData P) (J : PositiveCartan (ℂ ⊗[ℝ] g)) (h : ∀ x : g, x = 0) :
    FirstLevelAssertion ha D J := by
  intro X H Λ _ _ _ _ hout
  obtain ⟨α,_,_⟩ := hout
  have zero (x : ℂ ⊗[ℝ] g) : x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | add x y hx hy => rw [hx, hy, add_zero]
    | tmul c v => rw [h v, TensorProduct.tmul_zero]
  have he : J.positiveElement = 0 := Subtype.ext (zero _)
  exact (J.regular α (by rw [he]; simp)).elim

end ABPTV
end ClassicalFPP
