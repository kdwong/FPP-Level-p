import AlgebraicFPP.TypeACartan
import ClassicalFPP.CartanEigenspaces
import ClassicalFPP.GradingParabolic

/-! Stability of a diagonal Cartan under a Cartan involution. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.SectionNine

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  (P : CartanPair A₀ g₀)
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

theorem stable_under_cartan_involution (H : LieSubalgebra ℂ 𝔤)
    (h : ∀ X ∈ H, θ X ∈ H) : H.map (θ).toLieHom = H := by
  ext X
  constructor
  · rintro ⟨Y,hY,rfl⟩
    exact h Y hY
  · intro hX
    refine ⟨θ X,h X hX,?_⟩
    change θ (θ X) = X
    exact SectionSix.parabolic_complexTheta_involutive (P := P) X

end ClassicalFPP.SectionNine
