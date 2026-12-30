import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureRealBlocks
import AlgebraicFPP.OrthogonalRealEntries
import AlgebraicFPP.SpinTensorTranspose
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! A real tensor realization of the noncompact summand, with either
ordering of the two rows. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

open Module SectionSeven.Axes
variable {E I F K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)

local notation "L₁" => CompactRowIndex E I
local notation "L₂" => CompactRowIndex F K
local notation "g₀" => SignatureRealLieAlgebra E I F K
local notation "Φ" => signatureComplexificationEquiv E I F K


variable {n c : ℕ}
  (e : Fin n × Fin c ≃ CompactRowIndex E I × CompactRowIndex F K)

def signatureRealTensor :
    ((Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)) ≃ₗ[ℂ] P.p :=
  ((pairedBasis n c).equiv (Matrix.stdBasis ℂ L₁ L₂) e).trans
    (signatureRectangleEquiv P hθ).symm

theorem signatureRealTensor_rectangle (w : Fin n × Fin c) :
    signatureRectangle P (signatureRealTensor P hθ e (pairedBasis n c w)) =
      Matrix.single (e w).1 (e w).2 1 := by
  change signatureRectangleEquiv P hθ
    ((signatureRectangleEquiv P hθ).symm
      ((pairedBasis n c).equiv (Matrix.stdBasis ℂ L₁ L₂) e (pairedBasis n c w))) = _
  rw [LinearEquiv.apply_symm_apply,Basis.equiv_apply]
  exact Matrix.stdBasis_eq_single ℂ (e w).1 (e w).2

theorem signatureRealTensor_real (w : Fin n × Fin c) :
    complexificationConjugation (g₀) (signatureRealTensor P hθ e (pairedBasis n c w)).val =
      (signatureRealTensor P hθ e (pairedBasis n c w)).val := by
  apply (show Function.Injective (fun x ↦ (Φ) x) from (Φ).injective)
  apply Subtype.ext
  ext i j
  rw [signature_real_entry,signatureRectangle_matrix P hθ,signatureRealTensor_rectangle]
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks,Matrix.single] <;> split <;> simp

end ClassicalFPP.SectionSix
