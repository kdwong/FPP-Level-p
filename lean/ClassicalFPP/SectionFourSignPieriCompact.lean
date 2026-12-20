import ClassicalFPP.SectionFourSignPieriGraded
import ClassicalFPP.SectionFourSignExteriorTypes

/-! Equivariance of the homogeneous sign Pieri map for the original compact group. -/

noncomputable section

open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem atPoint_tensor_eq_map {A X Y : Type*} [CommRing A] [Bialgebra ℂ A]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (p : A →ₐ[ℂ] ℂ) (c : TauCeti.Comodule ℂ A X) (d : TauCeti.Comodule ℂ A Y) :
    let _ := c
    let _ := d
    atPoint p (tensor ℂ A X Y) = TensorProduct.map (atPoint p c) (atPoint p d) := by
  let _ := c
  let _ := d
  apply TensorProduct.ext'
  intro x y
  exact (atPoint_tensor p c d x y).trans (TensorProduct.map_tmul _ _ _ _).symm

variable (n a b : ℕ)
local notation "C" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "V₀" => Fin n → ℂ
local notation "E[" i "," j "]" => ((⋀[ℂ]^i V₀) ⊗[ℂ] (⋀[ℂ]^j V₀))

private local instance : AddCommGroup (E[1, 1] ⊗[ℂ] E[a, b]) := by
  let _ : AddCommGroup E[1, 1] := TensorProduct.addCommGroup
  let _ : AddCommGroup E[a, b] := TensorProduct.addCommGroup
  exact TensorProduct.addCommGroup

@[implicit_reducible] private def centralNativeSignPieriUntwisted :
    TauCeti.Comodule ℂ C (E[1, 1] ⊗[ℂ] E[a, b]) :=
  let _ := centralNativeExteriorTensor n 1 1
  let _ := centralNativeExteriorTensor n a b
  tensor ℂ C E[1, 1] E[a, b]

private theorem centralNativeSignPieriUntwisted_atPoint (p : C →ₐ[ℂ] ℂ) :
    atPoint (V := E[1, 1] ⊗[ℂ] E[a, b]) p (centralNativeSignPieriUntwisted n a b) =
      TensorProduct.map (atPoint (V := E[1, 1]) p (centralNativeExteriorTensor n 1 1))
        (atPoint (V := E[a, b]) p (centralNativeExteriorTensor n a b)) := by
  let _ := centralNativeExteriorTensor n 1 1
  let _ := centralNativeExteriorTensor n a b
  apply TensorProduct.ext'
  intro u v
  rw [TensorProduct.map_tmul]
  change LinearMap.tensorComponent p.toLinearMap
    ((centralNativeSignPieriUntwisted n a b).coact (u ⊗ₜ[ℂ] v)) =
      LinearMap.tensorComponent p.toLinearMap ((centralNativeExteriorTensor n 1 1).coact u) ⊗ₜ[ℂ]
      LinearMap.tensorComponent p.toLinearMap ((centralNativeExteriorTensor n a b).coact v)
  rw [centralNativeSignPieriUntwisted, tensor_coact, tensorCoact_tmul]
  generalize (centralNativeExteriorTensor n 1 1).coact u = x
  generalize (centralNativeExteriorTensor n a b).coact v = y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [TensorProduct.add_tmul, map_add, hx, hz]
  | tmul v α =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul w β =>
      simp only [tensorCombine_tmul_tmul, LinearMap.tensorComponent_tmul,
        TensorProduct.smul_tmul_smul, AlgHom.toLinearMap_apply, map_mul]

/-- The degree-one tensor and the two source exterior columns, with the
same inverse determinant twist as the target exterior columns. -/
@[implicit_reducible] def centralNativeSignPieriSource :
    TauCeti.Comodule ℂ C (E[1, 1] ⊗[ℂ] E[a, b]) :=
  let _ := centralNativeSignPieriUntwisted n a b
  twist (V := E[1, 1] ⊗[ℂ] E[a, b]) (centralNativeDeterminant n)⁻¹

private theorem signTwist_atPoint {A X : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup X] [Module ℂ X] (χ : GroupLike ℂ A) (d : TauCeti.Comodule ℂ A X)
    (p : A →ₐ[ℂ] ℂ) (v : X) :
    atPoint p (let _ := d; twist (V := X) χ) v = p (χ : A) • atPoint p d v := by
  change LinearMap.tensorComponent p.toLinearMap (shift X (χ : A) (d.coact v)) =
    p (χ : A) • LinearMap.tensorComponent p.toLinearMap (d.coact v)
  induction d.coact v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul v b => simp [shift, LinearMap.lTensor_tmul, smul_smul]

/-- The determinant character in the source acts on the two exterior
columns. The first two degree-one factors have the defining action. -/
theorem centralNativeSignPieriSource_atPoint (p : C →ₐ[ℂ] ℂ)
    (u : E[1, 1]) (v : E[a, b]) :
    atPoint p (centralNativeSignPieriSource n a b) (u ⊗ₜ[ℂ] v) =
      atPoint p (centralNativeExteriorTensor n 1 1) u ⊗ₜ[ℂ]
        atPoint p (centralNativeExteriorTensorDetInverse n a b) v := by
  rw [centralNativeSignPieriSource, signTwist_atPoint, centralNativeExteriorTensorDetInverse,
    signTwist_atPoint, centralNativeSignPieriUntwisted_atPoint, TensorProduct.map_tmul,
    TensorProduct.tmul_smul]

/-- The action of a compact point on the tensor of the two exterior powers. -/
theorem centralNativeExteriorTensor_atPoint (p : C →ₐ[ℂ] ℂ) :
    atPoint (V := E[a, b]) p (centralNativeExteriorTensor n a b) =
      TensorProduct.map (exteriorPower.map a (atPoint p (centralNativeCompactDefining n)))
        (exteriorPower.map b (atPoint p (centralNativeCompactDefining n))) := by
  rw [centralNativeExteriorTensor, atPoint_tensor_eq_map p
    (centralNativeCompactExterior n a) (centralNativeCompactExterior n b)]
  simp only [centralNativeCompactExterior, exteriorPower_atPoint]

private theorem gradedSignPieri_atPoint (p : C →ₐ[ℂ] ℂ) (z : E[1, 1] ⊗[ℂ] E[a, b]) :
    gradedSignPieri V₀ a b (atPoint p (centralNativeSignPieriUntwisted n a b) z) =
      atPoint p (centralNativeExteriorTensor n (1 + a) (1 + b)) (gradedSignPieri V₀ a b z) := by
  rw [centralNativeSignPieriUntwisted_atPoint, centralNativeExteriorTensor_atPoint n 1 1 p,
    centralNativeExteriorTensor_atPoint n a b p, centralNativeExteriorTensor_atPoint n (1 + a) (1 + b) p]
  exact (LinearMap.congr_fun (gradedSignPieri_natural
    (atPoint p (centralNativeCompactDefining n)) a b) z).symm

private theorem gradedSignPieri_untwisted_colinear :
    (gradedSignPieri V₀ a b).rTensor C ∘ₗ (centralNativeSignPieriUntwisted n a b).coact =
      (centralNativeExteriorTensor n (1 + a) (1 + b)).coact ∘ₗ gradedSignPieri V₀ a b := by
  apply LinearMap.ext
  intro z
  apply tensor_eq_of_algebraicPoints (B := C) (V := E[1 + a, 1 + b])
    (compactCoordinateAlgebraicPointsSeparate n)
  intro p
  change LinearMap.tensorComponent p.toLinearMap
    (TensorProduct.map (gradedSignPieri V₀ a b) LinearMap.id
      ((centralNativeSignPieriUntwisted n a b).coact z)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id]
  exact gradedSignPieri_atPoint n a b p z

/-- The homogeneous Pieri map is a morphism of the original compact
representations after twisting both sides by the inverse determinant. -/
theorem centralNativeSignPieri_colinear :
    (gradedSignPieri V₀ a b).rTensor C ∘ₗ (centralNativeSignPieriSource n a b).coact =
      (centralNativeExteriorTensorDetInverse n (1 + a) (1 + b)).coact ∘ₗ gradedSignPieri V₀ a b := by
  let f := gradedSignPieri V₀ a b
  let c : C := ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ C)
  let shiftSource := shift (E[1, 1] ⊗[ℂ] E[a, b]) c
  let shiftTarget := shift E[1 + a, 1 + b] c
  have h : f.rTensor C ∘ₗ shiftSource = shiftTarget ∘ₗ f.rTensor C := by
    apply TensorProduct.ext'
    intro x y
    rfl
  change f.rTensor C ∘ₗ (shiftSource ∘ₗ (centralNativeSignPieriUntwisted n a b).coact) =
    (shiftTarget ∘ₗ (centralNativeExteriorTensor n (1 + a) (1 + b)).coact) ∘ₗ f
  rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc,
    show f.rTensor C ∘ₗ (centralNativeSignPieriUntwisted n a b).coact =
      (centralNativeExteriorTensor n (1 + a) (1 + b)).coact ∘ₗ f from
      gradedSignPieri_untwisted_colinear n a b, LinearMap.comp_assoc]

end ClassicalFPP.SectionFour
