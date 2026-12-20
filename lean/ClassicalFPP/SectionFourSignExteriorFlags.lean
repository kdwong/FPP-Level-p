import ClassicalFPP.SectionFourSignExteriorTypes

/-! Exterior tensors obtained from the highest tensor by changing its ordered basis. -/

noncomputable section

open Matrix TauCeti.Comodule TauCeti.GeneralLinear ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ}
local notation "C" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n

/-- The point of the complexified compact group given by an invertible
matrix in the defining coordinates. -/
def nativePointOfMatrix (U : Matrix.GeneralLinearGroup (Fin n) ℂ) : C →ₐ[ℂ] ℂ :=
  (generalLinearToPoint (R := ℂ) n U).ofConv.comp
    (centralNativeCompactCoordinateEquiv n).symm.toAlgEquiv.toAlgHom

theorem nativeDefining_atPointOfMatrix (U : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    atPoint (nativePointOfMatrix U) (centralNativeCompactDefining n) = U.val.toLin' := by
  apply LinearMap.ext
  intro v
  change LinearMap.tensorComponent (nativePointOfMatrix U).toLinearMap
    ((centralNativeCompactDefining n).coact v) = _
  rw [centralNativeCompactDefining_component, ← centralNativeCompactCoordinateMatrix, Matrix.map_map]
  have hm : ∀ z : coordinateHopfAlgebra ℂ n,
      nativePointOfMatrix U (centralNativeCompactCoordinateEquiv n z) =
        (generalLinearToPoint (R := ℂ) n U).ofConv z := by
    intro z
    change (generalLinearToPoint (R := ℂ) n U).ofConv
      ((centralNativeCompactCoordinateEquiv n).symm (centralNativeCompactCoordinateEquiv n z)) = _
    rw [BialgEquiv.symm_apply_apply]
  have hmat : (genericMatrix ℂ n).map ((nativePointOfMatrix U).toLinearMap ∘ centralNativeCompactCoordinateEquiv n) =
      (genericMatrix ℂ n).map (generalLinearToPoint (R := ℂ) n U).ofConv := by
    ext i j
    exact hm _
  rw [hmat, map_genericMatrix_eq_coe_pointToGeneralLinear, WithConv.toConv_ofConv,
    pointToGeneralLinear_generalLinearToPoint]

/-- The exterior tensor action at a point is the tensor of the two
exterior actions multiplied by the inverse determinant. -/
theorem exteriorTensorDetInverse_atPoint {a b : ℕ} (p : C →ₐ[ℂ] ℂ)
    (u : ⋀[ℂ]^a (Fin n → ℂ)) (v : ⋀[ℂ]^b (Fin n → ℂ)) :
    atPoint p (centralNativeExteriorTensorDetInverse n a b) (u ⊗ₜ[ℂ] v) =
      p ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ C) •
        (exteriorPower.map a (atPoint p (centralNativeCompactDefining n)) u ⊗ₜ[ℂ]
          exteriorPower.map b (atPoint p (centralNativeCompactDefining n)) v) := by
  let c := (centralNativeDeterminant n)⁻¹
  let d := centralNativeExteriorTensor n a b
  have he := atPoint_tensor p (centralNativeCompactExterior n a) (centralNativeCompactExterior n b) u v
  change atPoint p d (u ⊗ₜ[ℂ] v) = _ at he
  rw [centralNativeCompactExterior, centralNativeCompactExterior, exteriorPower_atPoint,
    exteriorPower_atPoint] at he
  rw [← he]
  change LinearMap.tensorComponent p.toLinearMap (shift _ (c : C) (d.coact (u ⊗ₜ[ℂ] v))) =
    p (c : C) • LinearMap.tensorComponent p.toLinearMap (d.coact (u ⊗ₜ[ℂ] v))
  generalize d.coact (u ⊗ₜ[ℂ] v) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul w d => simp [shift, LinearMap.lTensor_tmul, smul_smul]

end ClassicalFPP.SectionFour
