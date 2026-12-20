import ClassicalFPP.OrdinaryOuterRealParabolic
import ClassicalFPP.SectionFourMovingSignEvaluation
import ClassicalFPP.SectionFourOriginalCompactTangentComparison

/-! The real tangent sum for the original central ordinary inducing datum. -/

noncomputable section

open AlgebraicGeometry LieAlgebra Scheme
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped TensorProduct Manifold

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η

/-- The actual analytic compact tangent and the real Lie algebra of the
prescribed central ordinary parabolic span the ambient real symplectic Lie algebra. -/
theorem centralOrdinaryParabolic_realTangent_sum
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    Function.Surjective
      (J.outerRealParabolic.incl.toLinearMap.coprod (originalCompactRealTangent n)) :=
  originalCompactRealTangent_coprod_surjective n _
    (J.outerRealParabolic_tangent_sum
      (centralOrdinaryParabolic_tangent_sum hs hpos η hη hlen hform J))

end ClassicalFPP.SectionFour
