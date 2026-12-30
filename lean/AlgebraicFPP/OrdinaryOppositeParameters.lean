import AlgebraicFPP.RealSplitDifferential
import AlgebraicFPP.OppositeCompactIntegral
import ClassicalFPP.OrdinaryCompactEquivalences

/-! The mixed ordinary-induction pairing for a real split parameter. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open Langlands.HarishChandra ClassicalFPP.ABPTV ClassicalFPP.RationalComodule
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

variable (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
  (K : CompactRealization A₀)

local notation "N" => J.data.outer
local notation "S" => J.data.outerSplit
local notation "ι₀" => TensorProduct.mk ℝ ℂ g₀ 1
local notation "κ" => K.complexPoints

/-- On the ordinary family attached to the actual parabolic, it is
enough to establish the positive invariant integral at the tempered
parameter. The variation in the split direction then determines the
mixed pairing at every pair of opposite real parameters. -/
theorem hasOppositeEvaluationPairing
    (hν : ∀ (H : G.splitSpace) (Y : g₀), H.val.val = (1 : ℂ) ⊗ₜ[ℝ] Y → (ν H).im = 0)
    (h₀ : (N).HasPositiveEvaluationForm P.preservesBracket Z (κ) (ι₀) ((S).character 0)) :
    (N).HasOppositeEvaluationPairing P.preservesBracket Z (κ) (ι₀)
      ((S).character (-ν)) ((S).character ν) := by
  let χ := fun t : ℂ ↦ (S).character (t • (-ν))
  have hχ₀ : χ 0 = (S).character 0 := by simp [χ]
  have hχ₁ : χ 1 = (S).character (-ν) := by simp [χ]
  have hχ₂ : χ (-1) = (S).character ν := by simp [χ]
  have hc := P.compact_equivalences J.leviPair (N) ρX.separates
    J.outerParabolic_sup_compact J.outer_tangent_intersection Z χ
    (fun t ↦ (S).compact_trivial _) 0
  have hneg (H : G.splitSpace) (Y : g₀) (h : H.val.val = (1 : ℂ) ⊗ₜ[ℝ] Y) :
      ((-ν) H).im = 0 := by rw [LinearMap.neg_apply, Complex.neg_im, hν H Y h, neg_zero]
  obtain ⟨ζ, ⟨hp, hk, hr⟩, _⟩ := J.exists_real_split_differential (-ν) hneg
  obtain ⟨a, ha⟩ := K.exists_real_adjoint C.realAdjoint
  rw [← hχ₁, ← hχ₂]
  refine (N).hasOppositeEvaluationPairing_of_zero P.preservesBracket Z (κ) (ι₀)
    J.outerParabolic_sup_inclusion K.separating a ha χ hc ζ hk ?_ hr ?_
  · intro t Y
    rw [hp]
    simp only [χ, (S).differential, LinearMap.smul_apply, smul_eq_mul, zero_mul, sub_zero]
  · rw [hχ₀]
    exact h₀

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
