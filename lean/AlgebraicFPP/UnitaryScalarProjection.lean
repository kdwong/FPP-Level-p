import SharedGK.Modules.Basic
import AlgebraicFPP.LinearTraceProjection
import ClassicalFPP.SectionSixUnitaryComplexification
import AlgebraicFPP.SphericalStabilizer

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [Fintype I] [DecidableEq I] {C : PositiveCartan g}

namespace MatrixRealization
open SectionSix

variable (D : Matrix I I ℝ)
  (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1)

include hD in
theorem traceCharacter_conjugation (X : Matrix I I ℂ) :
    traceCharacter (unitarySignatureConjugation D X) = -star (traceCharacter X) := by
  let J := D.map (algebraMap ℝ ℂ)
  change (-J * Xᴴ * J).trace / Fintype.card I = -star (X.trace / Fintype.card I)
  rw [neg_mul,neg_mul,Matrix.trace_neg,Matrix.trace_mul_comm _ J,← Matrix.mul_assoc,hD,
    one_mul,Matrix.trace_conjTranspose,star_div₀,star_natCast,neg_div]

include hD in
theorem traceCharacter_skew (X : unitarySignatureLie D) :
    star (traceCharacter X.val) = -traceCharacter X.val := by
  have h := traceCharacter_conjugation D hD X.val
  rw [(unitarySignatureConjugation_fixed_iff D hD X.val).mpr X.property] at h
  exact neg_eq_iff_eq_neg.mp h.symm

variable {g₀ : Type} [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Nonempty I]
  (M : MatrixRealization (ℂ ⊗[ℝ] g₀) I)
  (hM : ∀ x, M.φ (complexificationConjugation g₀ x) = unitarySignatureConjugation D (M.φ x))

include hD hM in
theorem traceProjection_conjugation (X : Matrix I I ℂ) :
    complexificationConjugation g₀ (M.traceProjection X) =
      M.traceProjection (unitarySignatureConjugation D X) := by
  have ho : unitarySignatureConjugation D 1 = -1 := by
    change -D.map (algebraMap ℝ ℂ) * star 1 * D.map (algebraMap ℝ ℂ) = -1
    rw [star_one,mul_one,neg_mul,hD]
  apply M.injective
  rw [hM,M.phi_traceProjection,M.phi_traceProjection,map_sub,
    (unitarySignatureConjugation D).map_smulₛₗ,ho,starRingEnd_apply,smul_neg,
    traceCharacter_conjugation D hD,neg_smul]

include hD hM in
/-- The projection onto the traceless summand is defined over the
real forms for the given Hermitian form. -/
theorem traceProjection_real (X : unitarySignatureLie D) :
    ∃ x : g₀, M.traceProjection X.val = 1 ⊗ₜ[ℝ] x := by
  have h := traceProjection_conjugation D hD M hM X.val
  rw [(unitarySignatureConjugation_fixed_iff D hD X.val).mpr X.property] at h
  obtain ⟨x,hx⟩ := ABPTV.exists_real_lie_element _ h
  exact ⟨x,hx.symm⟩

end MatrixRealization
end ClassicalFPP.SectionNine
