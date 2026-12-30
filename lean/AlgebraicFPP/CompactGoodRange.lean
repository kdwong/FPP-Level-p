import SharedGK.Modules.Basic
import AlgebraicFPP.ClassicalGoodRange
import AlgebraicFPP.CompactLinearTheorem

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open ClassicalLinearRealGroup
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

/-- The case of a compact original Lie algebra. -/
theorem ClassicalGoodRange.compact (h : ClassicalGoodRange) (H : ClassicalLinearRealGroup G) :
    letI := H.simple
    ∀ {A : Type} [CommRing A] [HopfAlgebra ℝ A] (P : CartanPair A 𝔤₀),
    P.theta = LieEquiv.refl → Theorem11 G H := by
  letI := H.simple
  intro A _ _ P ht
  exact InvariantDifferentials.theorem11_compact (H := H)
    (ht ▸ P.isCartan) (h.of_group (H := H))

end ClassicalFPP.ABPTV
