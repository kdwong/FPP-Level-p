import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import ClassicalFPP.SectionSixSignatureMatrices
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanInvolution

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix


attribute [local instance 100] LieRing.ofAssociativeRing
variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℝ (SignatureRealLieAlgebra E I F K)]

/-- On the real signature algebra the orthogonal involution is the
negative transpose and is therefore a Cartan involution. -/
theorem signature_cartan_involution :
    IsCartanInvolution (signatureRealCartan E I F K) := by
  let θ := signatureRealCartan E I F K
  have hp := posDef_derived_cartanForm_of_faithful_matrix θ
    (SignatureRealLieAlgebra E I F K).incl (fun _ _ h ↦ Subtype.ext h)
    (signatureRealCartan_eq_neg_transpose E I F K)
  letI : HasCentralRadical ℝ (SignatureRealLieAlgebra E I F K) :=
    hasCentralRadical_of_posDef_derived_cartanForm θ hp
  exact isCartanInvolution_of_posDef_derived θ (signatureRealCartan_involutive E I F K) hp

end ClassicalFPP.SectionSix
