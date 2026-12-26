import ClassicalFPP.SectionFourCentralOrdinaryNormalization
import ClassicalFPP.SectionFourCentralOrdinaryRadicalConjugation
import ClassicalFPP.SectionFourCentralOrdinaryCompactOrthogonality
import ClassicalFPP.CartanCompactInvariantTrace

/-! The actual compact trace identity and ordinary half-density. -/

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
local notation "U" => positiveRootSubalgebra (G).cartan (G).splitGrading
local notation "Q" => centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

private local instance : IsKilling ℂ g := isKilling_complexification

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The adjoint trace on the actual positive root nilradical vanishes at
every tangent vector of the full compact split-element stabilizer. -/
theorem centralOriginalOrdinaryCompactTraceZero_actual :
    CentralOrdinaryCompactTraceZero s hs hpos μ hμ hlen hform := by
  intro D
  let P := originalSymplecticCartanPair n
  let x : g := ((Q).inclusion D : g)
  have hx : complexificationLieEquiv P.theta x = x := by
    apply (cartan_compact_iff_theta_fixed (P := P) x).mp
    exact centralOriginalOrdinaryCompact_tangent_mem_k s hs D
  have hreal : ∀ v ∈ (U).toSubmodule,
      complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) v ∈
        (U).toSubmodule := by
    intro v hv
    exact centralOriginalOrdinaryRadical_conjugation
      s hs hpos μ hμ hlen hform v hv
  let A : Module.End ℂ U :=
    centralOriginalOrdinaryRadicalAction s hs hpos μ hμ hlen hform ((Q).inclusion D)
  have hA (v : U) : (A v : g) = ⁅x, (v : g)⁆ := rfl
  exact P.compact_trace_zero_on_real_subspace (U).toSubmodule hreal x hx A hA

/-- The actual central ordinary parabolic has its normalized half-density,
trivial on the full compact stabilizer and with differential equal to
half the trace of its positive nilradical. -/
def centralOriginalOrdinaryNormalizedData_actual :
    OrdinaryInduction.NormalizedData
      (originalSymplecticCartanPair n).pairCoordinates
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform) :=
  centralOriginalOrdinaryNormalizedData s hs hpos μ hμ hlen hform
    (centralOriginalOrdinaryCompactTraceZero_actual s hs hpos μ hμ hlen hform)

end ClassicalFPP.SectionFour
