import ClassicalFPP.RealWeightCoordinates
import ClassicalFPP.SectionNineShortRoots
import ClassicalFPP.RationalFirstLevel

/-! Compact weights and the spectrum of the primitive exterior square. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open Rows
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}

open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀

section Coordinates
variable {V : Type} [AddCommGroup V] [Module ℂ V] (q : V ≃ₗ[ℂ] (Fin n → ℂ))

def weight : (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℂ V :=
  realCoordinateWeightMap (Module.Basis.ofEquivFun q).dualBasis

def diag (x : Fin n → ℝ) := q.symm fun i ↦ (x i : ℂ)

theorem weight_eval (v : Fin n → ℝ) (Y : V) :
    weight q v Y = ∑ i, (v i : ℂ) * q Y i := by
  rw [coordinate_dual_evaluation q]
  simp only [weight, realCoordinateWeightMap_coefficients]

theorem weight_real (v x : Fin n → ℝ) : (weight q v (diag q x)).re = v ⬝ᵥ x := by
  simp [weight_eval, diag, Complex.re_sum, dotProduct]

end Coordinates

/-- The positive compact roots with their coroots, and the nonzero
weights of the primitive exterior square. The zero weight is allowed
in the upper bound, including low ranks. -/
structure Coordinates (D : CompactWeightData P) (n : ℕ) where
  q : D.h ≃ₗ[ℂ] (Fin n → ℂ)
  roots : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
    ∃ a : Fin n → ℝ, Positive a ∧ α.1.toLinear = weight q a ∧
      ∀ x, (weight q x (D.coroot α)).re * (a ⬝ᵥ a) = 2 * (x ⬝ᵥ a)
  vector : ∀ v : Fin n → ℝ, Short v → ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧
    ∀ Y : D.h, ⁅((Y : P.k) : 𝔤),u⁆ = weight q v Y • u
  spectrum : ∀ x (t : ℂ) (w : 𝔤), w ∈ P.p → w ≠ 0 →
    ⁅(((diag q x : D.h) : P.k) : 𝔤),w⁆ = t • w → t.re = 0 ∨ ∃ b, Short b ∧ t.re = b ⬝ᵥ x

end TypeC
end ClassicalFPP.SectionNine
