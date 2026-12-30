import ClassicalFPP.SectionFourSignExteriorTypes
import ClassicalFPP.SectionFourSignSymmetricDual
import ClassicalFPP.SectionFourPairDeterminantCharacter
import ClassicalFPP.SectionFourRationalEigenDeterminant

/-! The residual scalar lowest line in the native compact group. -/

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (m : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
local notation "B₀" => compactSymplecticCoordinateAlgebra m
local notation "B" => ℂ ⊗[ℝ] B₀
local notation "E" => originalCompactTangentEquiv m
local notation "F" => originalNativeCompactLieEquiv m
local notation "η" => centralNativeDeterminant m

@[implicit_reducible] private def nativeDeterminantLine (a : ℕ) : RationalRepresentation B₀ ℂ :=
  letI : TauCeti.Comodule ℂ B ℂ := TauCeti.Comodule.trivial
  ClassicalFPP.RationalComodule.twist (V := ℂ) ((η) ^ a)

private theorem nativeDeterminantLine_coact (a : ℕ) (z : ℂ) :
    (nativeDeterminantLine m a).coact z = z ⊗ₜ[ℂ] (((η) ^ a : GroupLike ℂ B) : B) := by
  change shift ℂ ((((η) ^ a : GroupLike ℂ B) : B)) (z ⊗ₜ[ℂ] (1 : B)) = _
  rw [shift, LinearMap.lTensor_tmul]
  simp

theorem nativeDeterminant_tangent (D : AlgebraicGroupLieAlgebra ℂ B) :
    tangentFunctional B D ((η) : B) = ((F) ((E).symm D)).trace := by
  letI := centralNativeCompactDefining m
  let X := (F) ((E).symm D)
  change tangentFunctional B D (Matrix.det (coefficientMatrix (C := B) (Pi.basisFun ℂ (Fin m)))) = _
  rw [tangent_det_coefficientMatrix]
  have h := congrArg (fun σ ↦ σ X) (centralNativeCompactDefining_matrixAction m)
  change coactComponent (tangentFunctional B ((E) ((F).symm X))) = X.toLin' at h
  have hx : (E) ((F).symm X) = D := by
    dsimp only [X]
    rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]
  rw [hx] at h
  rw [h, Matrix.trace_toLin'_eq]

theorem nativeDeterminant_atPoint (p : WithConv (B →ₐ[ℂ] ℂ)) :
    p.ofConv ((η) : B) = ((originalNativeSymplecticMatrixCoordinates m).points p).val.det := by
  letI := centralNativeCompactDefining m
  change p.ofConv (Matrix.det (coefficientMatrix (C := B) (Pi.basisFun ℂ (Fin m)))) = _
  rw [← det_coefficientMatrix_basis_independent (Pi.basisFun ℂ (Fin m)) (Module.finBasis ℂ (Fin m → ℂ)),
    ← det_atPoint p.ofConv (centralNativeCompactDefining m), centralNativeCompactDefining_atPoint_native]
  exact LinearMap.det_toLin' _

/-- A vector with the native scalar differential spans a rational line
with the specified determinant character at all complex compact points. -/
theorem lemma47OriginalScalarVector_atPoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation B₀ V) (a : ℕ) (v : V)
    (hv : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m c X v = ((a : ℂ) * X.trace) • v)
    (p : WithConv (B →ₐ[ℂ] ℂ)) :
    atPoint p.ofConv c v = (((originalNativeSymplecticMatrixCoordinates m).points p).val.det ^ a) • v := by
  let f : ℂ →ₗ[ℂ] V := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
  let d := nativeDeterminantLine m a
  letI := d
  letI := c
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Module.Finite.of_surjective (E).toLinearMap (E).surjective
  have ht (D : AlgebraicGroupLieAlgebra ℂ B) (z : ℂ) :
      f (lieAction ℂ D z) = lieAction V D (f z) := by
    change f (LinearMap.tensorComponent (tangentFunctional B D) (d.coact z)) =
      LinearMap.tensorComponent (tangentFunctional B D) (c.coact (z • v))
    rw [nativeDeterminantLine_coact, LinearMap.tensorComponent_tmul]
    change f (tangentFunctional B D ((η : B) ^ a) • z) = _
    rw [tangentFunctional_groupLike_pow (η),
      nativeDeterminant_tangent, map_smul, map_smul, map_smul]
    let X := (F) ((E).symm D)
    have h := hv X
    change LinearMap.tensorComponent (tangentFunctional B ((E) ((F).symm X))) (c.coact v) = _ at h
    have hx : (E) ((F).symm X) = D := by
      dsimp only [X]
      rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]
    rw [hx] at h
    rw [h]
    change ((a : ℂ) * X.trace) • z • v = z • (((a : ℂ) * X.trace) • v)
    exact smul_comm _ _ _
  let J : Hom ℂ B ℂ V := ⟨f, colinear_of_lieIntertwining_of_connected
    (compactCoordinateAlgebraicPointsSeparate m) (compactOriginalCoordinate_connected m) f ht⟩
  have h := atPoint_natural p.ofConv J.toLinearMap J.map_coact (1 : ℂ)
  change atPoint p.ofConv c (f 1) = f (atPoint p.ofConv d 1) at h
  have hz : atPoint p.ofConv d 1 = (((originalNativeSymplecticMatrixCoordinates m).points p).val.det ^ a) := by
    change LinearMap.tensorComponent p.ofConv.toLinearMap (d.coact (1 : ℂ)) = _
    rw [nativeDeterminantLine_coact, LinearMap.tensorComponent_tmul]
    change p.ofConv ((η : B) ^ a) * 1 = _
    rw [mul_one, map_pow, nativeDeterminant_atPoint]
  rw [hz] at h
  change atPoint p.ofConv c ((1 : ℂ) • v) =
    (((originalNativeSymplecticMatrixCoordinates m).points p).val.det ^ a) • v at h
  simpa only [one_smul] using h

/-- A linear functional of scalar determinant differential intertwines
the original compact action with the determinant character. -/
theorem lemma47OriginalScalarFunctional_atPoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation B₀ V) (a : ℕ) (f : V →ₗ[ℂ] ℂ)
    (hf : ∀ X : Matrix (Fin m) (Fin m) ℂ, ∀ v,
      f (originalCompactMatrixAction m c X v) = ((a : ℂ) * X.trace) • f v)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (v : V) :
    f (atPoint p.ofConv c v) = (((originalNativeSymplecticMatrixCoordinates m).points p).val.det ^ a) • f v := by
  let d := nativeDeterminantLine m a
  letI := d
  letI := c
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Module.Finite.of_surjective (E).toLinearMap (E).surjective
  have ht (D : AlgebraicGroupLieAlgebra ℂ B) (z : V) :
      f (lieAction V D z) = lieAction ℂ D (f z) := by
    change f (LinearMap.tensorComponent (tangentFunctional B D) (c.coact z)) =
      LinearMap.tensorComponent (tangentFunctional B D) (d.coact (f z))
    rw [nativeDeterminantLine_coact, LinearMap.tensorComponent_tmul]
    change _ = tangentFunctional B D ((η : B) ^ a) • f z
    rw [tangentFunctional_groupLike_pow (η), nativeDeterminant_tangent]
    let X := (F) ((E).symm D)
    have h := hf X z
    change f (LinearMap.tensorComponent (tangentFunctional B ((E) ((F).symm X))) (c.coact z)) = _ at h
    have hx : (E) ((F).symm X) = D := by
      dsimp only [X]
      rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]
    rwa [hx] at h
  let J : Hom ℂ B V ℂ := ⟨f, colinear_of_lieIntertwining_of_connected
    (compactCoordinateAlgebraicPointsSeparate m) (compactOriginalCoordinate_connected m) f ht⟩
  have h := (atPoint_natural p.ofConv J.toLinearMap J.map_coact v).symm
  change f (atPoint p.ofConv c v) = atPoint p.ofConv d (f v) at h
  rw [h]
  change LinearMap.tensorComponent p.ofConv.toLinearMap (d.coact (f v)) = _
  rw [nativeDeterminantLine_coact, LinearMap.tensorComponent_tmul]
  change p.ofConv ((η : B) ^ a) • f v = _
  rw [map_pow, nativeDeterminant_atPoint]

end ClassicalFPP.SectionFour
