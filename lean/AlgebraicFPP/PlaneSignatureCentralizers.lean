import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignatureFrame
import AlgebraicFPP.PlaneLeviCoordinates

/-! Matrix coordinates for the actual orthogonal signature in both orders. -/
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
  (P : CartanPair A (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  {n c r : ℕ}
  (f : RealFrame (CompactRowIndex E I) (CompactRowIndex F K) n c)
  (u : (Fin r × Bool) ↪ Fin n) (v : (Fin r × Bool) ↪ Fin c)
local notation "Idx" => OrthogonalCompactIndex E I F K
local notation "φ" => signatureComplexificationEquiv E I F K
local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K
local notation "κ" => killingForm ℂ (G)
local notation "L" => signatureMatrices E I F K
local notation "col" => orthogonalRowColor E I F K


open PairedLines
local notation "Q" => orthogonalSignatureMatrix E I F K
local notation "R" => lines f u v

theorem signed_lines : Nonempty (Signed (R) (Q) 1) := by
  have hs : (Q)ᵀ = (Q) := by rw [orthogonalSignatureMatrix_diagonal,diagonal_transpose]
  have hi := orthogonalSignatureMatrix_square E I F K
  have hm (w : (Fin r × Bool) ↪ (Idx)) (z : ℂ) (h : ∀ i, rowSign ((col) (w i)) = z) :
      columnSign (Q) w z := by
    intro j i
    rw [orthogonalSignatureMatrix_diagonal,diagonal_apply]
    by_cases he : j = w i
    · rw [he,h]
    simp [he]
  cases f with
  | first a b =>
    exact ⟨⟨fun _ ↦ one_mul _,hs,hi,1,one_mul _,hm _ _ (fun _ ↦ rfl),hm _ _ (fun _ ↦ rfl)⟩⟩
  | second a b =>
    exact ⟨⟨fun _ ↦ one_mul _,hs,hi,-1,by simp,hm _ _ (fun _ ↦ rfl),hm _ _ (fun _ ↦ neg_neg _ |>.symm)⟩⟩

include hθ in
theorem compact_transpose (Y : G) :
    Y ∈ P.k ↔ ((L) Y)ᵀ = -(L) Y := by
  have he : (L) ((complexificationLieEquiv P.theta) Y) = (Q) * (L) Y * (Q) := by
    rw [hθ]
    exact (congrArg Subtype.val (signatureComplexificationEquiv_cartan E I F K Y)).trans
      (orthogonalSignatureCartan_val E I F K _)
  have hs : (L) Y ∈ skewAdjointMatricesLieSubalgebra (Q) := ((φ) Y).property
  rw [mem_skewAdjointMatricesLieSubalgebra,mem_skewAdjointMatricesSubmodule] at hs
  change ((L) Y)ᵀ * (Q) = (Q) * (-(L) Y) at hs
  have ht : ((L) Y)ᵀ = -((Q) * (L) Y * (Q)) := by
    have h := congrArg (fun z ↦ z * (Q)) hs
    rw [mul_assoc,orthogonalSignatureMatrix_square,mul_one,Matrix.mul_neg,Matrix.neg_mul] at h
    exact h
  rw [cartan_compact_iff_complexTheta_fixed,ht,neg_inj,←he]
  exact ⟨fun h ↦ congrArg _ h,fun h ↦ (φ).injective (Subtype.ext h)⟩

theorem signature_planes {D : SplitMatrices P r (Idx)} (hl : D.L = (L))
    (hh : ∀ w, D.H w = ∑ i, (w i:ℂ) • ∑ t, element P hθ f u v (i,t)) :
    OrthogonalPlanes D (R) (Q) := by
  refine ⟨signed_lines f u v,?_,?_,?_⟩
  · rw [hl]
    intro Y
    constructor
    · rintro ⟨Y,rfl⟩
      exact ((φ) Y).property
    intro h
    exact ⟨(φ).symm ⟨Y,h⟩,congrArg Subtype.val ((φ).apply_symm_apply _)⟩
  · rw [hl]
    exact compact_transpose P hθ
  intro z
  rw [hl,hh]
  simp only [map_sum,map_smul,matrix,PairedLines.grade,PairedLines.block]

#print axioms signature_planes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
