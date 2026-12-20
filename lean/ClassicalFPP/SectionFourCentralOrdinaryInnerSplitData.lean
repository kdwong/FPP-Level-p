import ClassicalFPP.SectionFourCentralOrdinaryInnerNormalization
import ClassicalFPP.SectionFourCentralOrdinarySplitDataActual
import ClassicalFPP.RationalInvariantProjectionCorestriction

/-! The same split Cartan parameter on the actual inner ordinary parabolic. -/

noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "A" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "I" => centralOriginalInnerParabolic s hs hpos μ hμ hlen hform
local notation "Q" => centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform
local notation "J" => centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform
local notation "P" => centralOriginalCommonAmbientPair s hs μ
local notation "φ" => centralOriginalCommonOrdinaryComplexRestriction s hs μ

/-- The inner split projection is the restriction of the actual
Killing-orthogonal projection on the original ambient Lie algebra. -/
def centralOriginalCommonInnerSplitProjection : I →ₗ[ℂ] (G).splitSpace :=
  (centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform).comp
    (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform).toLinearMap

/-- Every split Cartan direction is attained by the inner projection. -/
theorem centralOriginalCommonInnerSplitProjection_surjective :
    Function.Surjective
      (centralOriginalCommonInnerSplitProjection s hs hpos μ hμ hlen hform) := by
  intro Y
  let H : (G).cartan := Y.val
  refine ⟨centralOriginalInnerCartanLift s hs hpos μ hμ hlen hform H, ?_⟩
  apply Subtype.ext
  change ((centralOriginalSplitProjection s hs hpos μ hμ hlen hform H.val :
    (G).splitSpace) : (G).cartan) = H
  rw [centralOriginalSplitProjection_cartan]
  have hY := Module.End.mem_eigenspace_iff.mp Y.property
  change (G).thetaCartan H = (-1 : ℂ) • H at hY
  rw [hY]
  module

/-- The inner split projection annihilates Lie brackets. -/
theorem centralOriginalCommonInnerSplitProjection_bracket_zero (X Z : I) :
    centralOriginalCommonInnerSplitProjection s hs hpos μ hμ hlen hform ⁅X, Z⁆ = 0 := by
  exact centralOriginalOrdinarySplitProjection_bracket_zero
    s hs hpos μ hμ hlen hform
    (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform X)
    (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform Z)

/-- The projection is fixed by the entire common compact stabilizer. -/
theorem centralOriginalCommonInnerSplitProjection_invariant (X : I) :
    (centralOriginalCommonInnerSplitProjection s hs hpos μ hμ hlen hform).rTensor A
      ((J).adjoint.coact X) =
      centralOriginalCommonInnerSplitProjection s hs hpos μ hμ hlen hform X
        ⊗ₜ[ℂ] (1 : A) := by
  let i := (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform).toLinearMap
  let π := centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform
  have hi := LinearMap.congr_fun
    (centralOriginalCommonInnerToOuter_adjoint s hs hpos μ hμ hlen hform) X
  have hp : ∀ Y : S, π.rTensor B ((Q).adjoint.coact Y) = π Y ⊗ₜ[ℂ] (1 : B) :=
    centralOriginalOrdinarySplitProjection_invariant s hs hpos μ hμ hlen hform
  change (π.comp i).rTensor A ((J).adjoint.coact X) = π (i X) ⊗ₜ[ℂ] (1 : A)
  calc
    _ = π.rTensor A (i.rTensor A ((J).adjoint.coact X)) := by
      rw [← LinearMap.rTensor_comp_apply]
    _ = π.rTensor A
        ((corestrictRationalComodule (φ).toCoalgHom (Q).adjoint).coact (i X)) := by
      change i.rTensor A ((J).adjoint.coact X) =
        (corestrictRationalComodule (φ).toCoalgHom (Q).adjoint).coact (i X) at hi
      exact congrArg (π.rTensor A) hi
    _ = π (i X) ⊗ₜ[ℂ] (1 : A) :=
      invariantProjection_corestrict φ (Q).adjoint π hp (i X)

/-- The inner split projection vanishes on the tangent Lie algebra of the
full common compact stabilizer. -/
theorem centralOriginalCommonInnerSplitProjection_compact_zero
    (D : AlgebraicGroupLieAlgebra ℂ A) :
    centralOriginalCommonInnerSplitProjection s hs hpos μ hμ hlen hform
      ((J).inclusion D) = 0 := by
  have hcoord : (P).inclusion D =
      ((Q).inclusion (coordinateTangentMap (φ) D) : g) := by
    change (originalSymplecticCartanPair n).inclusion
        (coordinateTangentMap (centralOriginalCommonComplexRestriction s hs μ) D) =
      (originalSymplecticCartanPair n).inclusion
        (coordinateTangentMap (centralOriginalOrdinaryComplexRestriction s hs)
          (coordinateTangentMap (φ) D))
    calc
      _ = (originalSymplecticCartanPair n).inclusion
          (coordinateTangentMap ((φ).comp
            (centralOriginalOrdinaryComplexRestriction s hs)) D) := by
              rw [centralOriginalCommonOrdinaryComplex_comp]
      _ = _ := congrArg (originalSymplecticCartanPair n).inclusion
        (DFunLike.congr_fun
          (coordinateTangentMap_comp
            (centralOriginalOrdinaryComplexRestriction s hs) (φ)) D)
  change centralOriginalSplitProjection s hs hpos μ hμ hlen hform
    ((P).inclusion D) = 0
  rw [hcoord]
  exact centralOriginalOrdinarySplitProjection_compact_zero
    s hs hpos μ hμ hlen hform (coordinateTangentMap (φ) D)

/-- The genuine inner normalized ordinary parabolic admits every
continuous character on the same split Cartan as the outer parabolic. -/
def centralOriginalCommonInnerSplitData :
    OrdinaryInduction.SplitData
      (centralOriginalCommonInnerNormalizedData s hs hpos μ hμ hlen hform)
      (G).splitSpace :=
  OrdinaryInduction.splitDataOfInvariantProjection
    (centralOriginalCommonInnerNormalizedData s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInnerSplitProjection s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInnerSplitProjection_surjective s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInnerSplitProjection_bracket_zero s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInnerSplitProjection_invariant s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInnerSplitProjection_compact_zero s hs hpos μ hμ hlen hform)

end ClassicalFPP.SectionFour
