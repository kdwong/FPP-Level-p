import ClassicalFPP.MatrixGeneralizedWeights
import ClassicalFPP.SectionNineCompactCoordinates
import ClassicalFPP.MatrixCorootTrace

/-! The trace formula for compact coroots in paired matrix coordinates. -/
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
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

/-- A faithful matrix action of the compact algebra, its diagonal
weights, and the trace pairing on the Cartan. -/
structure TraceCoordinates (D : CompactWeightData P) (n : ℕ) (I : Type) [Fintype I] where
  q : D.h ≃ₗ[ℂ] (Fin n → ℂ)
  compact : P.k →ₗ⁅ℂ⁆ Matrix I I ℂ
  compact_injective : Function.Injective compact
  coord : I → Module.Dual ℂ D.h
  entry (T : D.h) (x : P.k) (i j : I) :
    compact ⁅T,x⁆ i j = (coord i T - coord j T) * compact x i j
  trace_pair (T Y : D.h) :
    (compact T.val * compact Y.val).trace = 2 * ∑ j, q T j * q Y j

namespace TraceCoordinates
variable {I : Type} [Fintype I] (C : TraceCoordinates D n I)

theorem coroot_line (α : D.h.root) {a : Fin n → ℝ} (ha : α.1.toLinear = weight C.q a) :
    ∃ d : ℂ, ∀ i, C.q (D.coroot α) i = d * a i := by
  obtain ⟨X,Y,hxy⟩ := D.coroot_bracket α
  let c := (C.compact X.val * C.compact Y.val).trace
  have hc (T : D.h) : 2 * ∑ j, C.q T j * C.q (D.coroot α) j = weight C.q a T * c := by
    rw [← C.trace_pair, ← ha]
    have he : ⁅T.val,X.val⁆ = α.1 T • X.val :=
      matrix_genWeight_lie_eq_smul C.compact.toLinearMap C.compact_injective C.coord C.entry
        (α.1 : D.h → ℂ) X.val X.property T
    exact trace_root_bracket C.compact T.val X.val Y.val (D.coroot α).val (α.1 T) he hxy
  obtain ⟨d,hd⟩ := trace_coordinates C.q (D.coroot α) (weight C.q a) c hc
  refine ⟨d,fun i ↦ ?_⟩
  simpa only [weight,realCoordinateWeightMap_coefficients, Module.Basis.dualBasis_apply,
    Module.Basis.ofEquivFun_repr_apply] using hd i

theorem coroot (α : D.h.root) {a : Fin n → ℝ} (ha : α.1.toLinear = weight C.q a)
    (x : Fin n → ℝ) : (weight C.q x (D.coroot α)).re * (a ⬝ᵥ a) = 2 * (x ⬝ᵥ a) := by
  obtain ⟨d,hd⟩ := C.coroot_line α ha
  have he (y : Fin n → ℝ) : (weight C.q y (D.coroot α)).re = d.re * (y ⬝ᵥ a) := by
    simp [weight_eval, hd, Complex.re_sum, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h : d.re * (a ⬝ᵥ a) = 2 := by
    rw [← he,← ha, LieModule.Weight.toLinear_apply, D.coroot_normalized]
    norm_num
  rw [he,← h]
  ring

end TraceCoordinates
end TypeC
end ClassicalFPP.SectionNine
