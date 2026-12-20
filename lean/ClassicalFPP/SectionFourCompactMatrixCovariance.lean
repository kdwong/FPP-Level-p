import ClassicalFPP.SectionFourLemma47DiagonalConjugation
import ClassicalFPP.RationalCompactPairModule

/-! Covariance of the original compact differential in its native matrix coordinates. -/

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "P" => originalSymplecticCartanPair n
local notation "I" => Fin n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp I ℝ

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp I ℝ) := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- The original compact Lie action in native coordinates is covariant
for conjugation by each complex point of the compact algebraic group. -/
theorem originalCompactMatrixAction_conjugate_atPoint
    {V : Type*} [AddCommGroup V] [Module ℂ V] (c : RationalRepresentation A₀ V)
    (s : Matrix.GeneralLinearGroup I ℂ) (X : Matrix I I ℂ) (v : V) :
    let q := lemma47NativePointOfMatrix n s
    originalCompactMatrixAction n c (s.val * X * (s⁻¹).val) (atPoint q.ofConv c v) =
      atPoint q.ofConv c (originalCompactMatrixAction n c X v) := by
  intro q
  let C := originalNativeSymplecticMatrixCoordinates n
  let F := originalNativeCompactLieEquiv n
  let E := originalCompactTangentEquiv n
  let Y := F.symm X
  let D := E Y
  let Y' := E.symm (conjugateTangent q D)
  have hY : (P).inclusion D = Y.val := originalCompactTangentEquiv_inclusion n Y
  have hEY' : E Y' = conjugateTangent q D := E.apply_symm_apply _
  have hY' : (P).inclusion (conjugateTangent q D) = Y'.val :=
    (congrArg (P).inclusion hEY').symm.trans (originalCompactTangentEquiv_inclusion n Y')
  have hc := (P).algebraicPair.inclusion_conjugateTangent (P).preservesBracket
    (P).adjoint_differential (LieAlgebra.center_eq_bot (R := ℂ) (L := g)) q D
  rw [hY, hY'] at hc
  have hMat := C.adjoint q Y.val
  change (C.lie (atPoint q.ofConv (P).adjoint Y.val)).val = _ at hMat
  rw [hc, originalNativeCompactLieEquiv_coordinates, originalNativeCompactLieEquiv_coordinates] at hMat
  have hF : F Y = X := F.apply_symm_apply X
  have hq : C.points q = s := lemma47NativePointOfMatrix_apply n s
  change (symplecticLevi (F Y')).val =
    symplecticLeviGroupMatrix (C.points q) * (symplecticLevi (F Y)).val *
      symplecticLeviGroupMatrix (C.points q)⁻¹ at hMat
  rw [hF, hq] at hMat
  have hX : F Y' = s.val * X * (s⁻¹).val := by
    have h := congrArg (fun M : Matrix (I ⊕ I) (I ⊕ I) ℂ ↦ M.toBlocks₁₁) hMat
    simpa only [symplecticLevi, LieHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      symplecticLeviMatrix, symplecticLeviGroupMatrix, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.mul_zero, Matrix.zero_mul, add_zero] using h
  rw [← hX]
  let _ := c
  change lieAction V (E (F.symm (F Y'))) (atPoint q.ofConv c v) =
    atPoint q.ofConv c (lieAction V D v)
  rw [F.symm_apply_apply, hEY']
  exact lieAction_conjugate_atPoint c q D v

end ClassicalFPP.SectionFour

