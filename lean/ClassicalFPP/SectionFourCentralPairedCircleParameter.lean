import ClassicalFPP.SectionFourCentralOriginalCartanGeometry
import ClassicalFPP.SectionFourCentralCircle
import ClassicalFPP.SectionFourCentralPlaneWeights

/-! The compact parameter on each actual paired circle in the common Cartan. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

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
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "P" => originalSymplecticCartanPair n

/-- The original rotation on a mirrored pair, regarded as an element of
the actual common Cartan. -/
def centralOriginalPairedCartan (i : Fin n) (hi : i.val < s) : (G).cartan := by
  refine ⟨((centralPairedCartanDirection i).val : g), ?_⟩
  change ((centralPairedCartanDirection i).val : g) ∈ centralCommonCartan s hs
  rw [centralPairedCartanDirection_parameter]
  exact centralParameter_mem_commonCartan s hs (centralCircleCoordinates i)
    (centralCircleCoordinates_paired s hs i hi)

theorem centralOriginalPairedCartan_theta_fixed (i : Fin n) (hi : i.val < s) :
    (G).thetaCartan (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi) =
      centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi := by
  let H := centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi
  apply Subtype.ext
  have hp : (H.val : g) ∈ (P).k :=
    (centralPairedCartanDirection i).val.property
  have hθ := (cartan_compact_iff_theta_fixed (P) H.val).mp hp
  exact ((G).theta_include H).trans hθ

/-- Compact projection sends the paired common-Cartan direction to the
original circle generator, with no scalar change. -/
theorem centralOriginalPairedCartan_compactLift (i : Fin n) (hi : i.val < s) :
    (G).compactLift (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi) =
      centralPairedCartanDirection i := by
  let H := centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi
  have hθ := centralOriginalPairedCartan_theta_fixed
    s hs hpos μ hμ hlen hform i hi
  have hc := (G).compactLift_include H
  have hhalf : (1 / 2 : ℂ) • (H.val + ((G).thetaCartan H).val) = H.val := by
    rw [hθ, ← two_smul ℂ, smul_smul]
    norm_num
  apply Subtype.ext
  apply Subtype.ext
  exact hc.trans hhalf

/-- Each paired circle has compact parameter one, while its prescribed
lowest compact weight is two. These are the numerical parameters of D₂. -/
theorem centralOriginalPairedCartan_parameters (i : Fin n) (hi : i.val < s) :
    (G).lambda (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi) = 1 ∧
      originalNativeCompactWeight n (fun a ↦ (μ a : ℂ))
        ((G).compactLift (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi)) = 2 := by
  have hp := central_normal_paired_Cartan_weights μ hlen hform i hi
  constructor
  · change originalNativeCompactWeight n (fun a ↦ (signedContent μ a : ℂ))
      ((G).compactLift (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi)) = 1
    rw [centralOriginalPairedCartan_compactLift s hs hpos μ hμ hlen hform i hi]
    have he : (fun a : Fin n ↦ (signedContent μ a : ℂ)) =
        (fun a ↦ ((signedContent μ a : ℝ) : ℂ)) := by
      funext a
      norm_cast
    rw [he]
    exact hp.2
  · rw [centralOriginalPairedCartan_compactLift s hs hpos μ hμ hlen hform i hi]
    exact hp.1

end ClassicalFPP.SectionFour
