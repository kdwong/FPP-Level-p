import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneColumnsTransport
import AlgebraicFPP.SignatureDefiningAction
import AlgebraicFPP.SignatureIdeal

/-! The compact defining representation in the original orthonormal coordinates. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 295000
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

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))

local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "U₀" => orthogonalCompactBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "V₀" => orthogonalCompactBasisInverse (Fin ε) (Fin a) (Fin δ) (Fin b)


theorem signature_columns (hp : HasSignatureAction P) :
    ∃ c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) ((Idx) → ℂ), ∀ D,
      PlaneRotation.deriv c D = (L) (P.inclusion D) := by
  obtain ⟨V,_,_,d,b₀,hd⟩ := hp
  apply PlaneRotation.change_basis d b₀ (U₀) (V₀)
    (orthogonalCompactBasis_mul_inverse _ _ _ _) (orthogonalCompactBasis_inverse_mul _ _ _ _)
    (fun D ↦ (L) (P.inclusion D))
  intro D
  rw [hd,signaturePairedComplexificationEquiv_val,←signatureComplexificationEquiv_val]
  rfl

#print axioms signature_columns
end ClassicalFPP.OrdinaryGrading
