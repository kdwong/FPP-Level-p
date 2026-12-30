import AlgebraicFPP.RealParabolicTrace
import ClassicalFPP.CartanSplitSpectrum
import ClassicalFPP.GoodRangeUnitaryReflection

/-! Compact tangent span and the adjoint trace identity for a real parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

open CompactMultiplicity

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀)
  (Y : g₀) (hY : P.theta Y = -Y)

local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] Y
local notation "θ" => complexificationLieEquiv P.theta

include hY in
/-- The Cartan involution exchanges the two signs of the real grading. -/
theorem cartan_split_neg : (θ) (H) = -(H) := by
  rw [complexificationLieEquiv_tmul, hY, TensorProduct.tmul_neg]

include hY in
/-- The compact and parabolic tangent spaces span the Lie algebra,
including the case of the zero grading. -/
theorem real_parabolic_sup_compact :
    (nonnegativeAdjointSubalgebra (H)).toSubmodule ⊔ P.k.toSubmodule = ⊤ := by
  have hk : P.k.toSubmodule = Module.End.eigenspace (θ).toLinearMap 1 := by
    ext X
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact SectionSix.cartan_compact_iff_complexTheta_fixed P X
  rw [hk]
  exact nonnegativeAdjoint_sup_fixed_eq_top (θ)
    (SectionSix.parabolic_complexTheta_involutive (P := P)) (H)
    (P.cartan_split_neg Y hY) (P.split_adjoint_real_eigenspaces_eq_top Y hY)

variable [P.pairCoordinates.Presentation]

include hY in
/-- All three compact integration hypotheses follow from a real split
grading and reality of the adjoint action. -/
theorem real_parabolic_trace_data
    (hr : P.AdjointDefinedOverReal)
    (q : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀)) (hq : q = nonnegativeAdjointSubalgebra (H)) :
    (q.toSubmodule ⊔ P.k.toSubmodule = ⊤) ∧
    Nonempty (TraceCoordinates P.pairCoordinates q) ∧
    ∀ U ∈ q, (P.pairCoordinatesConjugation hr).lie U ∈ q := by
  have he : complexificationConjugation g₀ (H) = (H) := by
    rw [complexificationConjugation_tmul, map_one]
  subst q
  have hs := P.real_parabolic_sup_compact Y hY
  exact ⟨hs, P.ordinary_trace_coordinates (H) he (P.pairCoordinatesConjugation hr)
    (fun _ ↦ rfl) hs, real_nonnegative (H) he⟩

end ClassicalFPP.CartanPair
