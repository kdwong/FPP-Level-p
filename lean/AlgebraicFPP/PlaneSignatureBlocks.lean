import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignatureFrame
import AlgebraicFPP.PlaneSignatureAction
import AlgebraicFPP.PlaneStationaryInduction

/-! Ordinary split flags of a real orthogonal group from the defining compact representation. -/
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

namespace OrthogonalAxes
variable {E I F K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  {n c r : ℕ} {T : Type}
  (f : RealFrame (CompactRowIndex E I) (CompactRowIndex F K) n c)
  (u : (Fin r × T) ↪ Fin n) (v : (Fin r × T) ↪ Fin c)
local notation "Idx" => OrthogonalCompactIndex E I F K
local notation "φ" => signatureComplexificationEquiv E I F K
local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K
local notation "κ" => killingForm ℂ (G)
local notation "L" => signatureMatrices E I F K
local notation "col" => orthogonalRowColor E I F K

local notation "X" => element P hθ f u v
local notation "q" => lines f u v
variable [Fintype T] [Nonempty T]
  (ha : ∀ k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ, ∃ S : (Matrix (OrthogonalCompactIndex E I F K)
      (OrthogonalCompactIndex E I F K) ℂ)ˣ,
    ∀ y, signatureMatrices E I F K (atPoint k P.adjoint y) * S.val =
      S.val * signatureMatrices E I F K y)

include ha in
theorem split_axes :
    ∃ (D : SplitMatrices P r (Idx)) (z : ℂ), D.L = (L) ∧
      (∀ w, D.H w = ∑ i, (w i:ℂ) • ∑ a, (X) (i,a)) ∧
      (∀ i, D.axis i = ∑ a, (X) (i,a)) ∧ (∀ i, D.axis i ≠ 0) ∧
      (∀ i j, i ≠ j → κ (D.axis i) (D.axis j) = 0) ∧
      ∀ i, κ (D.axis i) (D.axis i) = z := by
  obtain ⟨D,hL,hH,hx,hn⟩ := (q).simultaneous P (L)
    (fun _ _ h ↦ (φ).injective (Subtype.ext h)) ha (X) (matrix P hθ f u v)
    (fun i ↦ signatureRealTensor_real P hθ f.rectangle (u i,v i))
    (fun i ↦ (signatureRealTensor P hθ f.rectangle (pairedBasis n c (u i,v i))).property)
  obtain ⟨ho,z,hz⟩ := lengths P hθ f u v
  exact ⟨D,z,hL,hH,hx,hn,fun i j h ↦ by rw [hx,hx,ho i j h],
    fun i ↦ by rw [hx,hz]⟩

#print axioms split_axes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
