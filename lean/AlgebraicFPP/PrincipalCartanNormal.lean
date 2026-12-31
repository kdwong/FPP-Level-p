import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalCartanPairs
import AlgebraicFPP.OrthogonalRealEntries
import AlgebraicFPP.CartanAdjointRoots

/-! The full Cartan basis is self-adjoint in the defining representation. -/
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


include hθ in
theorem matrix_adjoint (H : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)
    (h : ((Φ) H).valᴴ = ((Φ) H).val) :
    P.compactAdjoint H = H := by
  apply (Φ).injective
  apply Subtype.ext
  change ((Φ) (P.compactAdjoint H)).val = ((Φ) H).val
  unfold CartanPair.compactAdjoint
  rw [hθ,map_neg,signatureComplexificationEquiv_cartan]
  refine Eq.trans ?_ h
  rw [Submodule.coe_neg,orthogonalSignatureCartan_eq_neg_transpose,neg_neg]
  apply Matrix.ext
  intro i j
  rw [Matrix.transpose_apply,signature_real_entry]
  rfl

theorem cartan_self_adjoint (i : (I ⊕ K) ⊕ E × F) :
    P.compactAdjoint ((v₀) i).val = ((v₀) i).val := by
  refine matrix_adjoint E I F K P hθ _ ?_
  rcases i with i|i
  · rw [compact_axis_original]
    simp [skewUnit,Matrix.conjTranspose_smul, Matrix.conjTranspose_single]
    rw [← smul_neg,neg_sub]
  rw [extra_axis_original]
  simp [symmetricUnit, Matrix.conjTranspose_single,add_comm]

theorem cartan_normalized (i : (I ⊕ K) ⊕ E × F) :
    normalized ((Φ) ((v₀) i).val).val =
      Complex.I • skewUnit ((pairs E I F K) (.inl i)) ((pairs E I F K) (.inr i)) := by
  rcases i with i|i
  · rw [compact_axis_original,normalized_skew]
    · rfl
    · cases i <;> rfl
  rw [extra_axis_original,normalized_unpaired]
  rfl

#print axioms cartan_normalized
#print axioms cartan_self_adjoint
end ClassicalFPP.SectionSix.AxisOrder
