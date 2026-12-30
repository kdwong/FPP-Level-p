import AlgebraicFPP.SignaturePlaneTangent
import AlgebraicFPP.SpinAngularBasis

/-! Reversal of the simultaneous compact rotation. -/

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
open Module SectionSeven.Axes SectionSeven.Axes.RealFrame RationalComodule
open Langlands.LinearAlgebraicGroups
variable {n c : ℕ}
  (f : RealFrame (CompactRowIndex E I) (CompactRowIndex F K) n c)
local notation "J" => OrthogonalCompactIndex E I F K
local notation "S₀" => orthogonalSignatureMatrix E I F K
local notation "color" => orthogonalRowColor E I F K
local notation "𝔱" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)

local notation "Pl" m:max => {ij : Fin m × Fin m // ij.1 ≠ ij.2}

theorem signature_angular_reverse (τ : CompactType A) (p : Pl n) (q : Pl c) :
    ∃ p' q', angularGenerator (signaturePlane P hθ f) τ.action p' q' =
      -angularGenerator (signaturePlane P hθ f) τ.action p q := by
  let p' : Pl n := ⟨(p.val.2,p.val.1),Ne.symm p.property⟩
  let q' : Pl c := ⟨(q.val.2,q.val.1),Ne.symm q.property⟩
  have h₁ : signaturePlane P hθ f (.inl p') = -signaturePlane P hθ f (.inl p) := by
    apply signatureRealCompactMatrix_injective P
    rw [map_neg,signaturePlane_matrix,signaturePlane_matrix]
    exact (neg_sub _ _).symm
  have h₂ : signaturePlane P hθ f (.inr q') = -signaturePlane P hθ f (.inr q) := by
    apply signatureRealCompactMatrix_injective P
    rw [map_neg,signaturePlane_matrix,signaturePlane_matrix]
    exact (neg_sub _ _).symm
  have hneg (x : 𝔱) :
      CompactFactor.infinitesimal τ.action (-x) = -CompactFactor.infinitesimal τ.action x := by
    letI := τ.action
    exact map_neg (RationalComodule.lieAction (B := ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ)) x
  refine ⟨p',q',LinearMap.ext fun v ↦ ?_⟩
  rw [LinearMap.neg_apply,angularGenerator_apply,angularGenerator_apply,h₁,h₂,
    hneg,hneg,LinearMap.neg_apply,LinearMap.neg_apply,← neg_add,smul_neg]

end ClassicalFPP.SectionSix
