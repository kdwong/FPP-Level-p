import ClassicalFPP.RationalFirstLevel
import Mathlib.Tactic.Linarith

/-! The form on compact weights evaluated on a compact root. -/

noncomputable section
open LieAlgebra LieModule
open scoped TensorProduct
namespace ClassicalFPP.CompactWeightData
variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (D : CompactWeightData P)
local notation "B₀" => D.weightForm

theorem weightForm_root_eq_coroot (x : Module.Dual ℂ D.h) (γ : D.h.root)
    (hx : (x (D.coroot γ)).im = 0) :
    2 * B₀ x γ.1.toLinear = (x (D.coroot γ)).re * B₀ γ.1.toLinear γ.1.toLinear := by
  let v := γ.1.toLinear
  have he : x (D.coroot γ) = ((x (D.coroot γ)).re : ℂ) :=
    Complex.ext rfl (hx.trans (Complex.ofReal_im _).symm)
  have h := D.reflection_invariant γ x v
  rw [show v (D.coroot γ) = 2 from D.coroot_normalized γ, he, two_smul,
    show v - (v + v) = -v by abel] at h
  change B₀ (x - (x (D.coroot γ)).re • v) (-v) = B₀ x v at h
  simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul] at h
  linarith

end ClassicalFPP.CompactWeightData
