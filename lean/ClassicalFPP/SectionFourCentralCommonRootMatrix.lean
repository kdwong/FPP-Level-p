import ClassicalFPP.SectionFourCentralCommonRootWords

/-! Matrix entries of the actual common-Cartan root spaces. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "h" => centralCommonCartan s hs
local notation "C" => centralCommonCoordinates s hs
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).lie
local notation "E" => centralNativeFullCartanEquiv s hs
local notation "S" => MixedCartanCoordinates.element (centralPairedMatrix s hs)
  (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)

/-- The specified common coordinates are conjugation by the actual
mixed-Cartan change of frame. -/
theorem centralCommonCoordinates_matrix (X : g) :
    ((C) X).val = ((S)⁻¹).val * (symplecticComplexification X).val * (S).val := by
  change (MixedCartanCoordinates.lieCoordinates (centralPairedMatrix s hs)
    (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)
      (symplecticComplexification X)).val = _
  exact MixedCartanCoordinates.lieCoordinates_matrix _ _ _ _

/-- Every nonzero matrix entry of an actual common root vector has
the signed coordinate difference of that same root. -/
theorem centralCommon_root_matrix_entry
    (beta : (h).root) (X : g) (hX : X ∈ rootSpace (h) (beta.1 : (h) → ℂ))
    (p q : Fin n ⊕ Fin n) (hpq : ((C) X).val p q ≠ 0) (H : h) :
    beta.1 H = nativeSignedDiagonal (centralCommonCartanCoordinates s hs H) p -
      nativeSignedDiagonal (centralCommonCartanCoordinates s hs H) q := by
  obtain ⟨F, hF, hspace⟩ := centralCommon_exists_rootEquiv s hs
  let alpha := F.symm beta
  let Y := (centralNativeFullCartanAmbientEquiv s hs).symm X
  have hY : Y ∈ rootSpace (originalNativeFullCartan n)
      (alpha.1 : originalNativeFullCartan n → ℂ) := by
    apply (hspace alpha Y).mp
    rw [show centralNativeFullCartanAmbientEquiv s hs Y = X from
      (centralNativeFullCartanAmbientEquiv s hs).apply_symm_apply X,
      show F alpha = beta from F.apply_symm_apply beta]
    exact hX
  have hm : ((N) Y).val = ((C) X).val := by
    apply congrArg Subtype.val
    dsimp only [Y, centralNativeFullCartanAmbientEquiv]
    rw [LieEquiv.symm_trans, LieEquiv.symm_symm, LieEquiv.trans_apply,
      LieEquiv.apply_symm_apply]
  have hentry : ((N) Y).val p q ≠ 0 := by rw [hm]; exact hpq
  have hn := (originalNativeFull_genWeightSpace_iff n
    (alpha.1 : originalNativeFullCartan n → ℂ) Y).mp hY p q hentry
  have hb := hF alpha ((E).symm H)
  rw [show F alpha = beta from F.apply_symm_apply beta, (E).apply_symm_apply] at hb
  exact hb.trans (hn ((E).symm H))

end ClassicalFPP.SectionFour
