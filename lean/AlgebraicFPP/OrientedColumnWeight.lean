import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixInducingColumns
import ClassicalFPP.CompactTypeHighestComparison
import AlgebraicFPP.CompactCartanRoots

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module SectionFive
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)

namespace IntegralDatum

variable {R : IntegralDatum} {D : CompactWeightData P} {U V : CompactType A}
  {ρ : Representation ℂ (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) R.SmallSpace}
  {hP : P.AdjointDefinedOverReal} {η : Dual ℂ D.h}

/-- The signed column inclusion depends only on the highest weight.
In the middle degree the Hodge eigenvalue is unchanged. -/
theorem InducingColumns.of_same_weight (L : InducingColumns N Z U ρ hP)
    (hD : D.HasKillingNorm) (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (hU : D.IsHighestWeight U η) (hV : D.IsHighestWeight V η) :
    Nonempty (InducingColumns N Z V ρ hP) := by
  letI := V.action
  letI := U.action
  obtain ⟨f, hf⟩ := D.same_highest_equiv hs hc (D.compact_root_action hD) hV hU
  let g : IntertwiningMap (pointRepresentation V.action) (pointRepresentation U.action) :=
    ⟨f.toLinearMap, fun k ↦ LinearMap.ext fun v ↦
      (atPoint_natural k.ofConv f.toLinearMap f.map_coact v).symm⟩
  exact ⟨⟨L.fibre, L.sign,
    ⟨L.inclusion.j.comp g, L.inclusion.injective.comp hf.1, L.inclusion.planes,
      L.inclusion.lines, fun hm x ↦ L.inclusion.signed hm (g x)⟩,
    L.torus_real, L.sign_real⟩⟩

end IntegralDatum
end ClassicalFPP.SectionSix
