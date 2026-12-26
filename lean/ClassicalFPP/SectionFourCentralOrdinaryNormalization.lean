import ClassicalFPP.SectionFourCentralOrdinaryRadicalIdentification
import ClassicalFPP.OrdinaryHalfDensityFromTrace

/-! The ordinary normalization reduced to the compact adjoint trace. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "Q" => centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform
local notation "U" => positiveRootSubalgebra (G).cartan (G).splitGrading
local notation "N" => centralOriginalOrdinaryRelativeData s hs hpos μ hμ hlen hform

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance : IsKilling ℂ g :=
  isKilling_complexification
private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- Vanishing of the positive-root adjoint trace on the Lie algebra of
the actual full compact stabilizer. -/
def CentralOrdinaryCompactTraceZero : Prop :=
  ∀ D : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs),
    LinearMap.trace ℂ U
      (centralOriginalOrdinaryRadicalAction s hs hpos μ hμ hlen hform
        ((Q).inclusion D)) = 0

/-- Compact tangents in the derived parabolic have zero radical trace. -/
theorem centralOriginalOrdinaryCompactTraceZero_of_derived
    (hderived : ∀ D : AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs),
      ((Q).inclusion D : S) ∈ LieAlgebra.derivedSeries ℂ S 1) :
    CentralOrdinaryCompactTraceZero s hs hpos μ hμ hlen hform := by
  intro D
  let x : S := (Q).inclusion D
  have hz : LinearMap.trace ℂ (N).radical.V ((N).radical.action x) = 0 :=
    OrdinaryInduction.radicalTrace_zero_of_mem_derived (N) x (hderived D)
  exact (centralOriginalOrdinaryRadical_trace s hs hpos μ hμ hlen hform x).symm.trans hz

/-- Under the compact trace identity, the actual central real parabolic
has the normalized ordinary half-density, trivial on its compact part. -/
def centralOriginalOrdinaryNormalizedData
    (htrace : CentralOrdinaryCompactTraceZero s hs hpos μ hμ hlen hform) :
    OrdinaryInduction.NormalizedData
      (originalSymplecticCartanPair n).pairCoordinates
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform) :=
  OrdinaryInduction.normalizedDataOfTraceZero (N) (by
    intro D
    let x : S := (Q).inclusion D
    have hz : LinearMap.trace ℂ (N).radical.V ((N).radical.action x) = 0 :=
      (centralOriginalOrdinaryRadical_trace s hs hpos μ hμ hlen hform x).trans (htrace D)
    exact hz)

end ClassicalFPP.SectionFour
