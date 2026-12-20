import ClassicalFPP.SectionFourSymplecticLeviGroups

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "C" => Matrix I I ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℝ
local notation "spR" => LieAlgebra.Symplectic.sp I ℝ

theorem signatureConjugation_transpose (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) (X : M) :
    signatureConjugation ε hε X.transpose = (signatureConjugation ε hε X).transpose := by
  simp only [signatureConjugation_apply, Matrix.transpose_mul, signatureSwitch_transpose,
    Matrix.mul_assoc]

/-- The defining realification respects the original Cartan transpose. -/
theorem signedComplexRealification_star (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) (X : C) :
    signedComplexRealification ε hε (star X) =
      (signedComplexRealification ε hε X).transpose := by
  change signatureConjugation ε hε (complexMatrixRealification (star X)) = _
  rw [complexMatrixRealification_star, signatureConjugation_transpose]
  rfl

private theorem mem_skewLie_iff_add (F X : M) :
    X ∈ skewAdjointMatricesLieSubalgebra F ↔ X.transpose * F + F * X = 0 := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change X.transpose * F = F * (-X) ↔ _
  constructor
  · intro h
    rw [h, Matrix.mul_neg, neg_add_cancel]
  · intro h
    rw [Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left h

/-- The actual symplectic Lie equation is the original unitary Lie equation
in the defining complex coordinates. -/
theorem signedComplexRealification_lie_iff (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (X : C) :
    signedComplexRealification ε hε X ∈ spR ↔
      X ∈ unitarySignatureLie (Matrix.diagonal ε) := by
  let e := signatureConjugation ε hε
  let A := complexMatrixRealification X
  let K := doubledRealForm (Matrix.diagonal ε)
  have hAJ : Matrix.J I ℝ * A = A * Matrix.J I ℝ :=
    (complexMatrixRealification_commute_J X).eq.symm
  have heA : e (signedComplexRealification ε hε X) = A :=
    signatureConjugation_involutive ε hε A
  have heJ : e (Matrix.J I ℝ) = K * Matrix.J I ℝ := by
    rw [signatureConjugation_apply, signatureSwitch_J]
    change Matrix.fromBlocks 0 (-Matrix.diagonal ε) (Matrix.diagonal ε) 0 =
      Matrix.fromBlocks (Matrix.diagonal ε) 0 0 (Matrix.diagonal ε) *
        Matrix.fromBlocks 0 (-1) 1 0
    rw [Matrix.fromBlocks_multiply]
    simp
  have he : e ((signedComplexRealification ε hε X).transpose * Matrix.J I ℝ +
      Matrix.J I ℝ * signedComplexRealification ε hε X) =
      (A.transpose * K + K * A) * Matrix.J I ℝ := by
    rw [map_add, map_mul, map_mul, signatureConjugation_transpose, heA, heJ]
    rw [Matrix.add_mul, Matrix.mul_assoc K (Matrix.J I ℝ) A, hAJ]
    simp only [Matrix.mul_assoc]
  change signedComplexRealification ε hε X ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℝ) ↔
    A ∈ skewAdjointMatricesLieSubalgebra K
  rw [mem_skewLie_iff_add, mem_skewLie_iff_add]
  constructor
  · intro h
    have hz : (A.transpose * K + K * A) * Matrix.J I ℝ = 0 := by
      rw [← he, h, map_zero]
    have hz' := congrArg (fun Z : M ↦ Z * Matrix.J I ℝ) hz
    simpa only [Matrix.mul_assoc, Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one,
      Matrix.zero_mul, neg_eq_zero] using hz'
  · intro h
    apply e.injective
    rw [he, map_zero, h, Matrix.zero_mul]

/-- The centralizer as a Lie subalgebra of the original symplectic Lie algebra. -/
def signedSymplecticLeviLie (ε : I → ℝ) : LieSubalgebra ℝ spR :=
  (realMatrixCentralizer (signedSymplecticRotation ε)).comap (spR).incl

def signedUnitarySymplecticLieHom (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    unitarySignatureLie (Matrix.diagonal ε) →ₗ⁅ℝ⁆ signedSymplecticLeviLie ε where
  toFun X := ⟨⟨signedComplexRealification ε hε X.val,
      (signedComplexRealification_lie_iff ε hε X.val).mpr X.property⟩, by
    change signedSymplecticRotation ε * signedComplexRealification ε hε X.val -
      signedComplexRealification ε hε X.val * signedSymplecticRotation ε = 0
    exact sub_eq_zero.mpr (signedComplexRealification_commute ε hε X.val).eq.symm⟩
  map_add' X Y := Subtype.ext (Subtype.ext (map_add (signedComplexRealification ε hε) X.val Y.val))
  map_smul' a X := Subtype.ext (Subtype.ext (map_smul (signedComplexRealification ε hε) a X.val))
  map_lie' {X Y} := by
    apply Subtype.ext
    apply Subtype.ext
    exact (signedComplexRealification ε hε).toLieHom.map_lie X.val Y.val

theorem signedUnitarySymplecticLieHom_bijective (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) : Function.Bijective (signedUnitarySymplecticLieHom ε hε) := by
  constructor
  · intro X Y h
    apply Subtype.ext
    exact signedComplexRealification_injective ε hε
      (congrArg (fun a : signedSymplecticLeviLie ε ↦ a.val.val) h)
  · intro M₀
    have hc : Commute M₀.val.val (signedSymplecticRotation ε) := by
      exact (sub_eq_zero.mp (show signedSymplecticRotation ε * M₀.val.val -
        M₀.val.val * signedSymplecticRotation ε = 0 from M₀.property)).symm
    obtain ⟨X, hX⟩ := exists_signedComplexRealification ε hε M₀.val.val hc
    have hU : X ∈ unitarySignatureLie (Matrix.diagonal ε) := by
      apply (signedComplexRealification_lie_iff ε hε X).mp
      rw [hX]
      exact M₀.val.property
    exact ⟨⟨X, hU⟩, Subtype.ext (Subtype.ext hX)⟩

def signedUnitarySymplecticLieEquiv (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    unitarySignatureLie (Matrix.diagonal ε) ≃ₗ⁅ℝ⁆ signedSymplecticLeviLie ε :=
  LieEquiv.ofBijective (signedUnitarySymplecticLieHom ε hε)
    (signedUnitarySymplecticLieHom_bijective ε hε)

theorem signedUnitarySymplecticLieEquiv_matrix (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (X : unitarySignatureLie (Matrix.diagonal ε)) :
    (signedUnitarySymplecticLieEquiv ε hε X).val.val =
      signedComplexRealification ε hε X.val := rfl

end ClassicalFPP.SectionFour
