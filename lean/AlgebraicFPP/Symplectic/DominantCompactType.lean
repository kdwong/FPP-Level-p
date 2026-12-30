import AlgebraicFPP.Symplectic.ProductCompactAssembly
import AlgebraicFPP.Symplectic.CompactExhaustion
import AlgebraicFPP.Symplectic.DominantRow

/-! Rational compact types with prescribed dominant integral highest weights. -/

noncomputable section
open WithConv ClassicalFPP.UnitaryPieri ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] {p q : ℕ}

namespace UnitaryCompactCoordinates

variable (C : UnitaryCompactCoordinates A p q)

theorem hasHighestWeight_exists (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral) :
    ∃ τ : CompactType A, C.HasHighestWeight τ μ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := integral_rows hμ
  obtain ⟨L,hL⟩ := exists_row a ha
  obtain ⟨R,hR⟩ := exists_row b hb
  obtain ⟨τ,E,hE⟩ := assemble_factors C L R
  let D : Factors C τ := ⟨L,R,E,hE⟩
  exact ⟨τ,D.of_highest_rows hL hR⟩

def ofHighestWeight (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral) : CompactType A :=
  Classical.choose (C.hasHighestWeight_exists μ hμ)

theorem ofHighestWeight_spec (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral) :
    C.HasHighestWeight (C.ofHighestWeight μ hμ) μ :=
  Classical.choose_spec (C.hasHighestWeight_exists μ hμ)

end UnitaryCompactCoordinates
end ClassicalFPP
