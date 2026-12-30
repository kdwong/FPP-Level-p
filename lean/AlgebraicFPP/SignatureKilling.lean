import SharedGK.Modules.Basic
import ClassicalFPP.PairedOrthogonalCenter
import AlgebraicFPP.OrthogonalCartanInvolution

/-! Nondegeneracy of the Killing form for an orthogonal signature. -/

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

set_option quotPrecheck false
local notation "g₀" => SignatureRealLieAlgebra E I F K

/-- A nontrivial moving spin line requires at least three real axes.
At that rank the real orthogonal algebra is semisimple. -/
theorem signature_killing_of_card (h : 2 < Fintype.card (OrthogonalCompactIndex E I F K)) :
    IsKilling ℝ (g₀) := by
  have hz : LieAlgebra.center ℝ (g₀) = ⊥ := by
    apply bot_unique
    intro X hX
    have hh := (mem_maxTrivSubmodule ℝ (g₀) (g₀) X).mp hX
    exact CompactFactor.orthogonal_real_center (orthogonalCompactOpposite E I F K)
      (orthogonalCompactOpposite_involutive E I F K) h
      (signaturePairedComplexificationEquiv E I F K) X (fun y ↦ by
        rw [← lie_skew,hh,neg_zero])
  let θ := signatureRealCartan E I F K
  have hp := posDef_derived_cartanForm_of_faithful_matrix θ
    (SignatureRealLieAlgebra E I F K).incl (fun _ _ h ↦ Subtype.ext h)
    (signatureRealCartan_eq_neg_transpose E I F K)
  have hr := hasCentralRadical_of_posDef_derived_cartanForm θ hp
  exact (hasTrivialRadical_iff_isKilling ℝ (g₀)).mp ⟨hr.radical_eq_center.trans hz⟩

end ClassicalFPP.SectionSix
