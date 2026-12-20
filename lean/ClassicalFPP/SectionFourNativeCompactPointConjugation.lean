import ClassicalFPP.SectionFourCompactLeviPointConjugation

/-! The actual compact real involution in native unitary block coordinates. -/

noncomputable section
open Matrix WithConv
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem mapped_inverse {I A : Type*} [Fintype I] [DecidableEq I] [CommRing A]
    (U : Matrix.GeneralLinearGroup I A) (f : A →+* ℂ) :
    ((Matrix.GeneralLinearGroup.map f U)⁻¹).val = (U⁻¹).val.map f :=
  congrArg Units.val (map_inv (Matrix.GeneralLinearGroup.map f) U).symm

private theorem inverse_conjugate_transpose {I : Type*} [Fintype I] [DecidableEq I]
    (U V : Matrix.GeneralLinearGroup I ℂ) (h : V.val = (U⁻¹).val.conjTranspose) :
    (V⁻¹).val = U.val.conjTranspose := by
  have hm : V.val * U.val.conjTranspose = 1 := by
    rw [h, ← Matrix.conjTranspose_mul, U.mul_inv, Matrix.conjTranspose_one]
  calc
    _ = (V⁻¹).val * (V.val * U.val.conjTranspose) := by rw [hm, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, V.inv_mul, Matrix.one_mul]

variable (p q : ℕ) (a : ℝ) (ha : 0 < a)
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a
local notation "γ" => CoordinateConjugation.complexification (compactFactorCoordinateAlgebra p q a)
local notation "𝒞" => originalNativeUnitaryCompactCoordinates p q a ha
local notation "T" => compactFactorTopGeneralLinear p q a ha
local notation "D" => compactFactorBottomGeneralLinear p q a ha
local notation "U" => compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a)

private theorem auxiliary_top_conjugation (k : WithConv (B →ₐ[ℂ] ℂ)) :
    (T).val.map ((γ).point k).ofConv = (((T)⁻¹).val.map k.ofConv).conjTranspose := by
  have h := originalCompactLeviPointUnit_conjugation (p + q) (compactFactorSignedLevel p q a) k
  change (U).val.map ((γ).point k).ofConv =
    ((Matrix.GeneralLinearGroup.map k.ofConv.toRingHom (U))⁻¹).val.conjTranspose at h
  rw [mapped_inverse] at h
  ext i j
  have he := congrFun (congrFun h (finSumFinEquiv (.inl i))) (finSumFinEquiv (.inl j))
  change ((γ).point k).ofConv ((T).val i j) =
    conj (k.ofConv (((U)⁻¹).val (finSumFinEquiv (.inl j)) (finSumFinEquiv (.inl i)))) at he
  have hi := congrFun (congrFun (compactFactorUniversalBlocks_inverse p q a ha) (.inl j)) (.inl i)
  change ((U)⁻¹).val (finSumFinEquiv (.inl j)) (finSumFinEquiv (.inl i)) = ((T)⁻¹).val j i at hi
  exact he.trans (congrArg (fun x : B ↦ conj (k.ofConv x)) hi)

private theorem auxiliary_bottom_conjugation (k : WithConv (B →ₐ[ℂ] ℂ)) :
    (D).val.map ((γ).point k).ofConv = (((D)⁻¹).val.map k.ofConv).conjTranspose := by
  have h := originalCompactLeviPointUnit_conjugation (p + q) (compactFactorSignedLevel p q a) k
  change (U).val.map ((γ).point k).ofConv =
    ((Matrix.GeneralLinearGroup.map k.ofConv.toRingHom (U))⁻¹).val.conjTranspose at h
  rw [mapped_inverse] at h
  ext i j
  have he := congrFun (congrFun h (finSumFinEquiv (.inr i))) (finSumFinEquiv (.inr j))
  change ((γ).point k).ofConv ((D).val i j) =
    conj (k.ofConv (((U)⁻¹).val (finSumFinEquiv (.inr j)) (finSumFinEquiv (.inr i)))) at he
  have hi := congrFun (congrFun (compactFactorUniversalBlocks_inverse p q a ha) (.inr j)) (.inr i)
  change ((U)⁻¹).val (finSumFinEquiv (.inr j)) (finSumFinEquiv (.inr i)) = ((D)⁻¹).val j i at hi
  exact he.trans (congrArg (fun x : B ↦ conj (k.ofConv x)) hi)

private theorem native_top_point (k : WithConv (B →ₐ[ℂ] ℂ)) :
    ((𝒞).points k).1 = compactContragredientUnit (Matrix.GeneralLinearGroup.map k.ofConv.toRingHom (T)) := by
  apply Units.ext
  ext i j
  rw [(𝒞).topEvaluation]
  change k.ofConv ((𝒞).topEntry i j) = _
  rw [originalNativeUnitaryCompactCoordinates_top]
  change k.ofConv (((T)⁻¹).val j i) =
    ((Matrix.GeneralLinearGroup.map k.ofConv.toRingHom (T))⁻¹).val j i
  exact (congrFun (congrFun (mapped_inverse (T) k.ofConv.toRingHom) j) i).symm

private theorem native_bottom_point (k : WithConv (B →ₐ[ℂ] ℂ)) :
    ((𝒞).points k).2 = Matrix.GeneralLinearGroup.map k.ofConv.toRingHom (D) := by
  apply Units.ext
  ext i j
  rw [(𝒞).bottomEvaluation]
  change k.ofConv ((𝒞).bottomEntry i j) = _
  rw [originalNativeUnitaryCompactCoordinates_bottom]
  rfl

/-- The original compact conjugation is exactly inverse conjugate
transpose on both native unitary compact matrix blocks. -/
theorem originalNativeUnitaryCompactCoordinates_conjugation
    (k : WithConv (B →ₐ[ℂ] ℂ)) :
    (((𝒞).points ((γ).point k)).1).val = ((((𝒞).points k).1)⁻¹).val.conjTranspose ∧
    (((𝒞).points ((γ).point k)).2).val = ((((𝒞).points k).2)⁻¹).val.conjTranspose := by
  constructor
  · let A := Matrix.GeneralLinearGroup.map k.ofConv.toRingHom (T)
    let V := Matrix.GeneralLinearGroup.map ((γ).point k).ofConv.toRingHom (T)
    have hv : V.val = (A⁻¹).val.conjTranspose := by
      rw [mapped_inverse]
      exact auxiliary_top_conjugation p q a ha k
    have hi := inverse_conjugate_transpose A V hv
    rw [native_top_point, native_top_point]
    change (V⁻¹).val.transpose = A.val.transpose.conjTranspose
    rw [hi, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  · rw [native_bottom_point, native_bottom_point, mapped_inverse]
    exact auxiliary_bottom_conjugation p q a ha k

end ClassicalFPP.SectionFour
