import ClassicalFPP.SectionFourOrdinaryFlagSmoothScheme
import ClassicalFPP.SectionFourOrdinaryModularTrace

/-! The radical trace on the real Lie algebra of the actual flag parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem trace_ad_transport {L K : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing K] [LieAlgebra ℝ K]
    (e : L ≃ₗ⁅ℝ⁆ K) (X : L) :
    LinearMap.trace ℝ K (LieAlgebra.ad ℝ K (e X)) = LinearMap.trace ℝ L (LieAlgebra.ad ℝ L X) := by
  rw [← LieAlgebra.conj_ad_apply e, LinearMap.trace_conj']

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- The radical trace in the algebraic half-density is the complex scalar
extension of the adjoint trace of the actual smooth parabolic tangent. -/
theorem centralOrdinarySchemeRadicalTrace
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (y : centralSplitFunctions s hs)
    (hy : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs y)
    (F : SplitFlagSmoothScheme y.val) (X : F.RealParabolicLie) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J y hy F X
    let N := J.data.outer.parabolicData
    let Z : N.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    LinearMap.trace ℂ N.radical.V (N.radical.action Z) =
      (LinearMap.trace ℝ F.RealParabolicLie (LieAlgebra.ad ℝ F.RealParabolicLie X) : ℂ) :=
  (centralOrdinary_radical_trace_real hs hpos mu hmu hlen hform J
    (centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J y hy F X)).trans
    (congrArg Complex.ofReal (trace_ad_transport
      (centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J y hy F) X))

end ClassicalFPP.SectionFour
