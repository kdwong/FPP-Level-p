import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenHighestComparison
import ClassicalFPP.SectionSevenSource
import ClassicalFPP.ExactCompactMultiplicities
import ClassicalFPP.HermitianFormRestriction

/-! The whole-group case of the sign transfer. An isomorphism of
algebraic pairs of modules identifies the invariant forms and
the requisite compact isotypic spaces. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {μ ν : CompactType A₀} {χ : Dual ℂ D.h}

local notation "A" => ℂ ⊗[ℝ] A₀

open ClassicalFPP.SectionFive (ResidualPosition)
variable {X : HC.{0} ρP.pair} {h23 : ABPTV.Theorem23Statement P}
  {J : Representations.{0} P.pairCoordinates} (hP : P.AdjointDefinedOverReal)
  (hsep : SeparatingPointFamily fun p : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ p)
  (e : J.V ≃ₗ[ℂ] X.obj.V) (he : J.Intertwines (ABPTV.inCoordinates ρP X) e.toLinearMap)

include he hsep in
theorem pullback_whole (H : ABPTV.InvariantHermitianForm ρP X) :
    ∃ G : J.InvariantHermitianForm (P.pairCoordinatesConjugation hP),
      ∀ x y, G.toForm x y = H.toForm (e x) (e y) :=
  ⟨(H.toPairForm X hP hsep).pullback (Representations.ofMap _ he),fun _ _ ↦ rfl⟩

include he hsep in
theorem whole_origin : AtOrigin D X h23 (P.pairCoordinatesConjugation hP) J :=
  .whole e (pullback_whole hP hsep e he)

include he hsep C in
theorem whole_position {η Δ : Dual ℂ D.h} (hv : D.IsHighestWeight ν (η + Δ)) :
    ResidualPosition D X μ η Δ h23 (P.pairCoordinatesConjugation hP) J μ ν := by
  refine .whole e (pullback_whole hP hsep e he) (fun x hx ↦ ?_) (fun τ hτ x hx ↦ ?_)
  · exact CompactType.map_mem_isotypic μ (d := (ABPTV.inCoordinates ρP X).coaction) e.toLinearMap he.2.symm hx
  exact same_highest_isotypic C hv hτ (ABPTV.inCoordinates ρP X).coaction
    (CompactType.map_mem_isotypic ν e.toLinearMap he.2.symm hx)

end ClassicalFPP.SectionSeven
