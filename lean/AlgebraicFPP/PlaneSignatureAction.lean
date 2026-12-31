import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMatrixAdjoint
import AlgebraicFPP.SignatureDefiningAction
import AlgebraicFPP.SignatureIdeal

/-! The connected compact adjoint action on real coordinates in an orthogonal signature. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
variable {J : Type} [Fintype J] [DecidableEq J]

theorem unconjugate (U : (Matrix J J ℂ)ˣ) {A B C : Matrix J J ℂ}
    (h : U.inv * A * U.val * C = C * (U.inv * B * U.val)) :
    A * (U.val * C * U.inv) = U.val * C * U.inv * B := by
  have he := congrArg (fun Y ↦ U.val * Y * U.inv) h
  simp only [← Matrix.mul_assoc,Units.val_inv,Matrix.one_mul] at he
  rw [Matrix.mul_assoc _ U.val U.inv,Units.val_inv,Matrix.mul_one] at he
  simpa only [Matrix.mul_assoc] using he

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [R : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "D" => orthogonalPairingMatrix
  (orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b))
local notation "U₀" => orthogonalCompactBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "V₀" => orthogonalCompactBasisInverse (Fin ε) (Fin a) (Fin δ) (Fin b)

theorem signature_conjugates (hp : HasSignatureAction P)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) :
    ∃ S : (Matrix (Idx) (Idx) ℂ)ˣ, ∀ x, (L) (atPoint k P.adjoint x) * S.val = S.val * (L) x := by
  obtain ⟨V,_,_,d,b₀,hd⟩ := hp
  obtain ⟨M,hM⟩ := compact_matrix_action R hc d b₀
    ((skewAdjointMatricesLieSubalgebra (D)).incl.comp (φ).toLieHom) hd k
  let U : (Matrix (Idx) (Idx) ℂ)ˣ :=
    ⟨U₀,V₀,orthogonalCompactBasis_mul_inverse _ _ _ _,orthogonalCompactBasis_inverse_mul _ _ _ _⟩
  refine ⟨U * M * U⁻¹,fun x ↦ unconjugate U (C := M.val) ?_⟩
  have h := hM x
  change ((φ) (atPoint k P.adjoint x)).val * M.val = M.val * ((φ) x).val at h
  rw [signaturePairedComplexificationEquiv_val,signaturePairedComplexificationEquiv_val,
    ← signatureComplexificationEquiv_val,← signatureComplexificationEquiv_val] at h
  exact h

#print axioms signature_conjugates
end ClassicalFPP.OrdinaryGrading
