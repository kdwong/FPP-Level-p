import ClassicalFPP.SectionSixShift
import ClassicalFPP.SpectralPartEigenbasis

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "T" => Q.noncompactRadicalSubspace

/-- The determinant weight of the noncompact nilradical is the sum of its
weights in any simultaneous weight basis. -/
theorem noncompactShift_eq_sum_of_weightBasis {J : Type*} [Fintype J]
    (b : Module.Basis J ℂ T) (μ : J → C.Weight)
    (hb : ∀ (j : J) (H : D.h),
      ⁅(C.includeCompact H : 𝔤), (((b j : T) : Q.u) : 𝔤)⁆ =
        μ j H • (((b j : T) : Q.u) : 𝔤)) :
    C.noncompactShift = ∑ j, μ j := by
  classical
  letI := Q.noncompactRadicalCoaction C.ambientPoints C.leviPoints
  apply LinearMap.ext
  intro H
  let A := RationalComodule.lieAction (B := B) T (C.tangent H)
  have he (j : J) : A (b j) = μ j H • b j := by
    apply Subtype.ext
    apply Subtype.ext
    change (((A (b j) : T) : Q.u) : 𝔤) = μ j H • (((b j : T) : Q.u) : 𝔤)
    rw [SectionSix.noncompact_lieAction_bracket Q C.ambientPoints C.leviPoints,
      C.tangent_eq, ← C.include_eq H]
    exact hb j H
  change LinearMap.trace ℂ T A = _
  rw [LieCochain.trace_eq_sum_of_eigenbasis A b (fun j ↦ μ j H) he, LinearMap.sum_apply]

end ClassicalFPP.BottomLayerCartan
