import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalCrossUnit
import AlgebraicFPP.PrincipalNormalMatrix
import AlgebraicFPP.SignatureToralPlanes
import AlgebraicFPP.OrthogonalAxisInclusion

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option Elab.async false
set_option quotPrecheck false
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 655000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.AxisOrder
open SectionSeven.Axes

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  [Subsingleton E] [Subsingleton F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)


local notation "φ" => signaturePairedComplexificationEquiv E I F K
local notation "v₀" => signatureOriginalFullCartanBasis E I F K P hθ D Q C hD

local notation "Φ" => signatureComplexificationEquiv E I F K
local notation "b₀" => signatureChosenCompactCartanEquiv E I F K P D hθ hD

def pairs : ((I ⊕ K) ⊕ E × F) ⊕ ((I ⊕ K) ⊕ E × F) ↪ OrthogonalCompactIndex E I F K where
  toFun := Sum.elim (Sum.elim (signaturePlaneStart E F) (fun u ↦ .inl (.inl u.1)))
    (Sum.elim (signaturePlaneEnd E F) (fun u ↦ .inr (.inl u.2)))
  inj' := by
    rintro (((i|i)|⟨i,j⟩)|((i|i)|⟨i,j⟩)) (((k|k)|⟨k,l⟩)|((k|k)|⟨k,l⟩)) <;>
      simp [signaturePlaneStart,signaturePlaneEnd]
    · exact fun h ↦ ⟨h,Subsingleton.elim _ _⟩
    · exact fun h ↦ ⟨Subsingleton.elim _ _,h⟩

theorem extra_axis_original (i : E × F) :
    ((Φ) ((v₀) (.inr i)).val).val = -symmetricUnit (.inl (.inl i.1)) (.inr (.inl i.2)) := by
  let Y := ((v₀) (.inr i)).val
  let B₀ := orthogonalCompactBasis E I F K
  let B₁ := orthogonalCompactBasisInverse E I F K
  have he := signature_axis_unpaired E I F K P hθ D Q C hD i
  rw [signaturePairedComplexificationEquiv_val,← signatureComplexificationEquiv_val,
    ← unpaired_axis_conjugate E I F K] at he
  have h := congrArg (fun Z ↦ B₀ * Z * B₁) he
  have inv : B₀ * B₁ = 1 := orthogonalCompactBasis_mul_inverse E I F K
  dsimp only [B₀,B₁] at h inv
  simp only [← Matrix.mul_assoc,inv,Matrix.one_mul] at h
  simpa only [Matrix.mul_assoc,inv,Matrix.mul_one] using h

theorem compact_axis_original (i : I ⊕ K) :
    ((Φ) ((v₀) (.inl i)).val).val =
      Complex.I • skewUnit (signaturePlaneStart E F i) (signaturePlaneEnd E F i) := by
  have hi : (Basis.ofEquivFun (b₀)) i = signatureToralUnit P hθ D hD i := by
    apply (b₀).injective
    simp only [Basis.coe_ofEquivFun,signatureToralUnit,LinearEquiv.apply_symm_apply]
    funext j
    simp [Pi.single_apply,eq_comm,apply_ite Complex.ofReal]
  rw [signature_full_axis_compact,hi]
  exact signatureToralUnit_matrix P hθ D hD i

#print axioms compact_axis_original
#print axioms extra_axis_original
end ClassicalFPP.SectionSix.AxisOrder
