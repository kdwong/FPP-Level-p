import ClassicalFPP.SectionFourCentralHalfRootEmbedding

/-! The actual root selection and its full compact pair module for SR--V 4.2. -/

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

/-- The genuine half-root datum for the prescribed central symplectic
geometry, including the actual action of its full common compact stabilizer. -/
def centralOriginalHalfRootData :
    OrdinaryInduction.SRV.HalfRootData
      (centralOriginalInductionGeometry s hs hpos μ hμ hlen hform) where
  thetaRoot := centralOriginalThetaRoot s hs hpos μ hμ hlen hform
  thetaRoot_weight := centralOriginalThetaRoot_weight s hs hpos μ hμ hlen hform
  thetaRoot_involutive := centralOriginalThetaRoot_involutive s hs hpos μ hμ hlen hform
  chosen := centralOriginalHalfRootChoice s hs hpos μ hμ hlen hform
  chosen_mem := centralOriginalHalfRootChoice_mem s hs hpos μ hμ hlen hform
  chosen_exact := centralOriginalHalfRootChoice_exact s hs hpos μ hμ hlen hform
  halfModule := centralOriginalHalfRootPairModule s hs hpos μ hμ hlen hform
  finite := centralOriginalHalfRootPairModule_finite s hs hpos μ hμ hlen hform
  embedding := centralOriginalHalfRootEmbedding s hs hpos μ hμ hlen hform
  embedding_injective :=
    centralOriginalHalfRootEmbedding_injective s hs hpos μ hμ hlen hform
  embedding_range := centralOriginalHalfRootEmbedding_range s hs hpos μ hμ hlen hform
  embedding_coaction :=
    centralOriginalHalfRootEmbedding_coaction s hs hpos μ hμ hlen hform
  embedding_action := centralOriginalHalfRootEmbedding_action s hs hpos μ hμ hlen hform

end ClassicalFPP.SectionFour
