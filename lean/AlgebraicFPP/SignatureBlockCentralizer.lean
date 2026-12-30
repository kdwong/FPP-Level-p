import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureRealBlocks
import ClassicalFPP.PairedMatrixRoots

/-! The compact centralizer of a real rectangular block. -/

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


section
variable {L R : Type} [Fintype L] [Fintype R]

/-- The stabilizer Lie algebra for the orthogonal left and right actions
on the rectangular matrix is zero. -/
def RegularRectangle (M : Matrix L R ℂ) : Prop :=
  ∀ U : Matrix L L ℂ, ∀ V : Matrix R R ℂ,
    U.transpose = -U → V.transpose = -V → U * M = M * V → U = 0 ∧ V = 0

theorem RegularRectangle.transpose {M : Matrix L R ℂ} (h : RegularRectangle M) :
    RegularRectangle M.transpose := by
  intro U V hu hv he
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_mul,transpose_transpose,hu,hv,
    Matrix.mul_neg,Matrix.neg_mul,neg_inj] at ht
  exact (h V U hv hu ht.symm).symm
end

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


include hθ in
theorem signature_compact_blocks (Y : P.k) :
    ∃ U : Matrix L₁ L₁ ℂ, ∃ V : Matrix L₂ L₂ ℂ, U.transpose = -U ∧ V.transpose = -V ∧
      ((Φ) Y.val).val = fromBlocks U 0 0 V := by
  have h := (cartan_compact_iff_complexTheta_fixed P Y.val).mp Y.property
  have ht := congrArg (fun x ↦ ((Φ) x).val) h
  rw [hθ,signatureComplexificationEquiv_cartan] at ht
  have hu := ht
  rw [orthogonalSignatureCartan_val,orthogonalSignatureMatrix_conjugation,
    matrixTheta_eq_self_iff] at ht
  rw [orthogonalSignatureCartan_eq_neg_transpose,neg_eq_iff_eq_neg] at hu
  refine ⟨((Φ) Y.val).val.toBlocks₁₁,((Φ) Y.val).val.toBlocks₂₂,?_,?_,?_⟩
  · ext i j
    exact congrFun (congrFun hu (.inl i)) (.inl j)
  · ext i j
    exact congrFun (congrFun hu (.inr i)) (.inr j)
  · ext (i | i) (j | j)
    · rfl
    · exact ht (.inl i) (.inr j) (by simp [orthogonalRowColor])
    · exact ht (.inr i) (.inl j) (by simp [orthogonalRowColor])
    · rfl

include hθ in
theorem regularRectangle_centralizer (X : P.p) (hX : RegularRectangle (signatureRectangle P X))
    (Y : P.k) (h : ⁅X.val,Y.val⁆ = 0) : Y.val = 0 := by
  obtain ⟨U,V,hu,hv,hm⟩ := signature_compact_blocks P hθ Y
  have he := congrArg (fun z ↦ ((Φ) z).val) h
  rw [LieEquiv.map_lie,map_zero] at he
  change ((Φ) X.val).val * ((Φ) Y.val).val - ((Φ) Y.val).val * ((Φ) X.val).val = 0 at he
  rw [sub_eq_zero,signatureRectangle_matrix P hθ X,hm,
    fromBlocks_multiply,fromBlocks_multiply,fromBlocks_inj] at he
  have hm' : U * signatureRectangle P X = signatureRectangle P X * V := by
    simpa using he.2.1.symm
  obtain ⟨rfl,rfl⟩ := hX U V hu hv hm'
  apply (show Function.Injective (fun x ↦ (Φ) x) from (Φ).injective)
  dsimp only
  rw [map_zero]
  apply Subtype.ext
  rw [hm]
  ext (i | i) (j | j) <;> rfl

end ClassicalFPP.SectionSix
