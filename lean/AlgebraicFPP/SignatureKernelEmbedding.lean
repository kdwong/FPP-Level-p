import ClassicalFPP.OrthogonalKernelEquiv
import AlgebraicFPP.SignatureMatrixRestriction

/-! The orthogonal real factor on the zero eigenspace of the grading. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 2600
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E I F K R T : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
  {j : OrthogonalCompactIndex E R F T → OrthogonalCompactIndex E I F K}
local notation "J" => OrthogonalCompactIndex E I F K
local notation "g₀" => SignatureRealLieAlgebra E I F K
local notation "l₀" => SignatureRealLieAlgebra E R F T
local notation "φ" => signaturePairedComplexificationEquiv E I F K
local notation "ψ" => signaturePairedComplexificationEquiv E R F T
local notation "o" => orthogonalCompactOpposite E I F K
local notation "p" => orthogonalCompactOpposite E R F T
local notation "c₀" => orthogonalRowColor E I F K
local notation "c₁" => orthogonalRowColor E R F T
local notation "a₀" => signatureLength E I F K
local notation "a₁" => signatureLength E R F T
local notation "θ" => complexificationLieEquiv (signatureRealCartan E I F K)
local notation "θ₁" => complexificationLieEquiv (signatureRealCartan E R F T)

variable [Nonempty (OrthogonalCompactIndex E R F T)]
  (H : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)

local notation "U" => block (φ) (Set.range j) H
local notation "ho" => orthogonalCompactOpposite_involutive E I F K
local notation "hp" => orthogonalCompactOpposite_involutive E R F T

/-- The real Lie algebra of the retained signature, in the prescribed
paired coordinates. The two involutions are inherited from the ambient
real group. -/
theorem signature_kernel_embedding
    (hj : Function.Injective j) (hop : ∀ i, j ((p) i) = (o) (j i))
    (hc : ∀ i, (c₀) (j i) = (c₁) i) (ha : ∀ i, (a₀) (j i) = (a₁) i)
    (d : J → ℂ) (hd : ((φ) H).val = diagonal d) (hz : ∀ i, d (j i) = 0)
    (ht : ∀ X : U, (θ) X.val ∈ U)
    (hr : ∀ X : U, complexificationConjugation (g₀) X.val ∈ U) :
    ∃ e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U),
      (∀ x, (e ((θ₁) x)).val = (θ) (e x).val) ∧
      (∀ x, (e (complexificationConjugation (l₀) x)).val = complexificationConjugation (g₀) (e x).val) ∧
      ∀ x, ((φ) (e x).val).val.submatrix j j = ((ψ) x).val := by
  let r := kernelEquiv (ho) (hp) hj hop (φ) H d hd hz
  let e := (ψ).trans r.symm
  have he (x : ℂ ⊗[ℝ] l₀) : r (e x) = (ψ) x := r.apply_symm_apply _
  have hm (x : ℂ ⊗[ℝ] l₀) : ((φ) (e x).val).val.submatrix j j = ((ψ) x).val :=
    congrArg Subtype.val (he x)
  have hu (x : ℂ ⊗[ℝ] l₀) (Y : U)
      (h : ((φ) Y.val).val.submatrix j j = ((ψ) x).val) : (e x).val = Y.val :=
    congrArg Subtype.val (r.injective ((he x).trans (Subtype.ext h.symm)))
  refine ⟨e,?_,?_,hm⟩
  · intro x
    exact hu _ ⟨_,ht (e x)⟩ (signature_submatrix_theta hc (hm x))
  intro x
  exact hu _ ⟨_,hr (e x)⟩ (signature_submatrix_real hc ha (hm x))

end ClassicalFPP.SectionSix
