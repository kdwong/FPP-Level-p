import AlgebraicFPP.RealSplitProjection
import AlgebraicFPP.OrdinaryTangentSum
import AlgebraicFPP.CompactRealization
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.RealPointHermitianAlgebraic
import ClassicalFPP.GoodRangeUnitaryReflection

/-! Real parameters and the adjoint action in the compact realization. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "N" => J.data.outer
local notation "p" => J.data.outer.parabolicData.parabolic

theorem outerParabolic_sup_inclusion :
    (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤ := by
  rw [P.range_eq_fixed]
  exact J.outerParabolic_sup_compact

/-- The split differential has a unique extension vanishing on the
compact Lie algebra. Its values on the real form are real. -/
theorem exists_real_split_differential (ν : Module.Dual ℂ G.splitSpace)
    (hν : ∀ (H : G.splitSpace) (Y : g₀), H.val.val = (1 : ℂ) ⊗ₜ[ℝ] Y → (ν H).im = 0) :
    ∃! ζ : Module.Dual ℂ g,
      (∀ Y : p, ζ Y.val = ν (J.data.outerSplit.projection Y)) ∧
      (∀ D, ζ (P.inclusion D) = 0) ∧ (∀ X : g₀, (ζ (1 ⊗ₜ[ℝ] X)).im = 0) := by
  have hi : ∀ Y : p, Y.val ∈ P.inclusion.range →
      Y ∈ (N).parabolicData.parabolicPair.inclusion.range := by
    rw [P.range_eq_fixed]
    exact J.outer_tangent_intersection
  obtain ⟨ζ, ⟨hp, hk⟩, hu⟩ := (N).exists_splitDifferentialExtension
    J.data.outerSplit ν J.outerParabolic_sup_inclusion hi
  refine ⟨ζ, ⟨hp, hk, ?_⟩, fun z hz ↦ hu z ⟨hz.1, hz.2.1⟩⟩
  intro X
  obtain ⟨⟨Y, Z⟩, he⟩ := J.outerRealParabolic_surjective X
  change Y.val + Z.val = X at he
  let Y' : p := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
  have hc : (1 : ℂ) ⊗ₜ[ℝ] Z.val ∈ P.inclusion.range := by
    rw [P.range_eq_fixed]
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] Z, ?_⟩
    change P.kReal.incl.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] Z) = _
    rw [LinearMap.baseChange_tmul]
    rfl
  obtain ⟨D', hD'⟩ := hc
  have hk' : ζ ((1 : ℂ) ⊗ₜ[ℝ] Z.val) = 0 :=
    (congrArg ζ hD').symm.trans (hk D')
  rw [← he, TensorProduct.tmul_add, map_add, hk', add_zero]
  change (ζ Y'.val).im = 0
  rw [hp, J.outer_split]
  obtain ⟨W, hW⟩ := J.splitProjection_real Y.val
  exact hν _ W hW

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

namespace ClassicalFPP.ABPTV.CompactRealization

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (K : CompactRealization A₀)

open RationalComodule

/-- The adjoint action of each real compact point takes a real
tangent vector to a real tangent vector. -/
theorem exists_real_adjoint (hr : P.AdjointDefinedOverReal) :
    ∃ a : K.K → g₀ → g₀, ∀ k X,
      atPoint (K.complexPoints k).ofConv P.adjoint ((1 : ℂ) ⊗ₜ[ℝ] X) =
        (1 : ℂ) ⊗ₜ[ℝ] a k X := by
  let F := fun (k : K.K) (X : g₀) ↦
    atPoint (K.complexPoints k).ofConv P.adjoint ((1 : ℂ) ⊗ₜ[ℝ] X)
  refine ⟨fun k X ↦ complexificationPart Complex.reLm (F k X), ?_⟩
  intro k X
  let γ := P.pairCoordinatesConjugation hr
  have hp : γ.coordinate.point (K.complexPoints k) = K.complexPoints k :=
    complexificationConjugation_fixed_realPoint (K.point k).ofConv
  have h := γ.adjoint (K.complexPoints k) ((1 : ℂ) ⊗ₜ[ℝ] X)
  have hx : γ.lie ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] X := by
    change complexificationConjugation g₀ _ = _
    rw [complexificationConjugation_tmul, map_one]
  rw [hp, hx] at h
  let z := F k X
  change complexificationConjugation g₀ z = z at h
  change z = (1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm z
  let U := complexificationPart Complex.reLm z
  let V := complexificationPart Complex.imLm z
  have hd : z = (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V := complexification_eq_parts z
  have hd' := congrArg (complexificationConjugation g₀) hd
  rw [h, map_add, complexificationConjugation_tmul, map_one,
    complexificationConjugation_tmul, Complex.conj_I, TensorProduct.neg_tmul] at hd'
  change z = (1 : ℂ) ⊗ₜ[ℝ] U
  apply (smul_right_inj (show (2 : ℂ) ≠ 0 by norm_num)).mp
  rw [two_smul, two_smul]
  exact (congrArg₂ (· + ·) hd hd').trans (by abel)

end ClassicalFPP.ABPTV.CompactRealization
