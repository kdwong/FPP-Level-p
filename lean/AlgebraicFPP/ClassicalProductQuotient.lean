import SharedGK.Modules.Basic
import AlgebraicFPP.ClassicalProductFactor
import AlgebraicFPP.ConnectedCorollary102

noncomputable section
open LieAlgebra WithConv Langlands.RealCoveringGroups
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule ABPTV

namespace ABPTV
open ClassicalLinearRealGroup

/-- Corollary 10.2 in terms of the assertions of Theorem 1.1 on the
individual classical groups. The map on regular functions is the pullback
of the covering. The ring A is the compact coordinate ring of the quotient
and its Lie algebra is identified by the differential. -/
theorem corollary102_of_theorem11 (F : ClassicalFactor) (L : List ClassicalFactor)
    (h : ∀ N ∈ F :: L, LeftTheorem11 N.G₀ N.G)
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] :
    let M := ProductFactor.finiteProduct F.factor (L.map ClassicalFactor.factor)
    ∀ (P : CartanPair A M.g) (p : Inflation A M.A),
      p.upstairs P = M.P →
      ∀ D : CompactWeightData P, D.HasKillingNorm →
      ∀ C : PositiveCartan (ℂ ⊗[ℝ] M.g),
        LeftFirstLevelAssertion (p.compact_image M.K).linearlyReductive D C := by
  intro M P p he
  have hm : ∀ N ∈ F.factor :: L.map ClassicalFactor.factor,
      ∃ Y ∈ F :: L, Y.factor = N := fun N hn ↦ List.mem_map.mp
        (show N ∈ (F :: L).map ClassicalFactor.factor from hn)
  refine corollary102_of_connected_factors F.factor (L.map ClassicalFactor.factor)
    ?_ ?_ (p.compact_image M.K).linearlyReductive P p he
  · intro N hn
    obtain ⟨Y,_,rfl⟩ := hm N hn
    exact Y.connected
  · intro N hn
    obtain ⟨Y,hY,rfl⟩ := hm N hn
    exact Y.assertion (h Y hY)

end ABPTV
end ClassicalFPP
