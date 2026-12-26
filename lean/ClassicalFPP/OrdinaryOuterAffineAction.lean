import ClassicalFPP.OrdinaryOuterCompactRealization
import ClassicalFPP.OrdinaryInductionAffineAction

/-! The affine infinitesimal action on a prescribed ordinary family. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {α : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C α} (J : InductionGeometry G O T)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "N" => J.data.outer
local notation "p" => J.data.outer.parabolicData.parabolic
local notation "S" => J.data.outerSplit

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual ordinary modules along any affine ray have a common
compact realization and an affine Lie action there. On the inducing fibre,
its linear term is the split differential extended by zero on the compact
Lie algebra. -/
theorem outer_exists_affineAction
    (hA : AlgebraicPointsSeparate A) (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    {K : Type*} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (Z : GKModule.{u} J.leviPair) (ν z : Module.Dual ℂ G.splitSpace) :
    let χ (t : ℂ) := (S).character (ν + t • z)
    let X (t : ℂ) := J.data.ordinaryFrom Z (ν + t • z)
    let ev (t : ℂ) := (N).parameterEvaluation P.preservesBracket (χ t) Z
    ∃ E : ∀ t : ℂ, (X 0).V ≃ₗ[ℂ] (X t).V,
      (∀ t, (E t).toLinearMap.rTensor A ∘ₗ (X 0).coact = (X t).coact ∘ₗ (E t).toLinearMap) ∧
      (∀ t x, ev t (E t x) = ev 0 x) ∧
      ∃ ζ : Module.Dual ℂ g,
        (∀ Y : p, ζ Y.val = z ((S).projection Y)) ∧ (∀ D₀, ζ (P.inclusion D₀) = 0) ∧
        let π := (N).parameterTransportedAction P.preservesBracket Z χ E
        (∀ t Y x, π t Y x = π 0 Y x + t • (π 1 Y x - π 0 Y x)) ∧
        ∀ t Y x, ev 0 (π t Y x - π 0 Y x) = (t * ζ Y) • ev 0 x := by
  intro χ X ev
  have hspan' : (p).toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [P.range_eq_fixed]
    exact hspan
  let ν₀ : Module.Dual ℂ G.splitSpace := ν + (0 : ℂ) • z
  have hCompact := J.outer_exists_compactRealization hA hspan Z ν₀
  obtain ⟨M, hM, hMe, _⟩ := hCompact
  let E : ∀ t : ℂ, (X 0).V ≃ₗ[ℂ] (X t).V := fun t ↦ M (ν + t • z)
  have hE (t : ℂ) : (E t).toLinearMap.rTensor A ∘ₗ (X 0).coact =
      (X t).coact ∘ₗ (E t).toLinearMap := hM (ν + t • z)
  have he (t : ℂ) (x : (X 0).V) : ev t (E t x) = ev 0 x :=
    LinearMap.congr_fun (hMe (ν + t • z)) x
  have hI (Y : p) (hY : Y.val ∈ P.pairCoordinates.inclusion.range) :
      Y ∈ (N).parabolicData.parabolicPair.inclusion.range := by
    apply J.outer_tangent_intersection
    change Y.val ∈ P.inclusion.range at hY
    rwa [P.range_eq_fixed] at hY
  obtain ⟨ζ, ⟨hp, hζ⟩, _⟩ := (N).exists_splitDifferentialExtension (S) z hspan' hI
  have hχ (t : ℂ) (Y : p) : (χ t).differential Y - (χ 0).differential Y = t * ζ Y.val := by
    change ((S).character (ν + t • z)).differential Y -
      ((S).character (ν + (0 : ℂ) • z)).differential Y = _
    rw [(S).differential, (S).differential, hp]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      zero_mul, add_zero, add_sub_cancel_left]
  exact ⟨E, hE, he, ζ, hp, hζ,
    (N).parameterTransportedAction_affine P.preservesBracket Z hspan' κ hκ χ E hE he ζ hζ hχ,
    (N).parameterTransportedAction_evaluation P.preservesBracket Z hspan' χ E hE he ζ hζ hχ⟩

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
