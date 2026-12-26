import ClassicalFPP.SectionFiveQuaternionicGradedParabolic
import ClassicalFPP.SectionFiveQuaternionicSiegelLevi

/-! The original real Siegel Levi and its full unitary Lie algebra. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra ClassicalFPP.SectionFour ClassicalFPP.SectionSix

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]
local notation "M" => Matrix I I ℂ
local notation "spC" => LieAlgebra.Symplectic.sp I ℂ
local notation "D[" ε "]" => (Matrix.diagonal ε).map (algebraMap ℝ ℂ)
local notation "H[" ε "]" => (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ)

omit [Fintype I] in
private theorem signature_blocks (ε : I → ℝ) :
    H[ε] = Matrix.fromBlocks D[ε] 0 0 D[ε] := by
  simp only [doubledRealForm, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero (algebraMap ℝ ℂ))]

theorem quaternionicSiegelConjugation (ε : I → ℝ) (A : M) :
    unitarySignatureConjugation (doubledRealForm (Matrix.diagonal ε)) (symplecticLevi A).val =
      (symplecticLevi (unitarySignatureConjugation (Matrix.diagonal ε) A)).val := by
  have ht : D[ε].transpose = D[ε] := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.map_apply, hij, eq_comm]
  change -H[ε] * (symplecticLeviMatrix A).conjTranspose * H[ε] =
    symplecticLeviMatrix (-D[ε] * A.conjTranspose * D[ε])
  rw [signature_blocks]
  simp only [symplecticLeviMatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, neg_zero, zero_add, add_zero,
    Matrix.transpose_mul, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, ht, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, Matrix.mul_assoc]

theorem quaternionicSiegelLie_mem_iff (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) (A : M) :
    symplecticLevi A ∈ quaternionicSymplecticRealLie ε ↔
      A ∈ unitarySignatureLie (Matrix.diagonal ε) := by
  have hD : D[ε] * D[ε] = 1 := by
    have h := congrArg Matrix.toBlocks₁₁ (quaternionicSignatureForm_square ε hε)
    rw [signature_blocks] at h
    have h1 : (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ).toBlocks₁₁ = 1 := by
      ext i j
      change (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (.inl i) (.inl j) = (1 : Matrix I I ℂ) i j
      simp [Matrix.one_apply]
    simpa only [Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero,
      Matrix.toBlocks_fromBlocks₁₁, h1] using h
  change (symplecticLevi A).val ∈ unitarySignatureLie (doubledRealForm (Matrix.diagonal ε)) ↔ _
  rw [← unitarySignatureConjugation_fixed_iff _ (quaternionicSignatureForm_square ε hε),
    quaternionicSiegelConjugation]
  have hi : Function.Injective (fun B : M ↦ (symplecticLevi B).val) := by
    intro B C h
    exact congrArg Matrix.toBlocks₁₁ h
  rw [hi.eq_iff]
  exact unitarySignatureConjugation_fixed_iff _ hD A

def quaternionicUnitarySiegelLieHom (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    unitarySignatureLie (Matrix.diagonal ε) →ₗ⁅ℝ⁆ quaternionicSymplecticRealLie ε where
  toFun A := ⟨symplecticLevi A.val, (quaternionicSiegelLie_mem_iff ε hε A.val).mpr A.property⟩
  map_add' A B := Subtype.ext (map_add symplecticLevi A.val B.val)
  map_smul' c A := Subtype.ext (by
    change symplecticLevi ((c : ℂ) • A.val) = (c : ℂ) • symplecticLevi A.val
    exact map_smul symplecticLevi (c : ℂ) A.val)
  map_lie' {A B} := Subtype.ext (symplecticLevi.map_lie A.val B.val)

theorem quaternionicUnitarySiegelLieHom_injective (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    Function.Injective (quaternionicUnitarySiegelLieHom ε hε) := by
  intro A B h
  apply Subtype.ext
  exact congrArg (fun X : quaternionicSymplecticRealLie ε ↦ X.val.val.toBlocks₁₁) h

theorem quaternionicUnitarySiegelLieHom_range (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (X : quaternionicSymplecticRealLie ε) :
    X ∈ (quaternionicUnitarySiegelLieHom ε hε).range ↔
      X.val.val.toBlocks₁₂ = 0 ∧ X.val.val.toBlocks₂₁ = 0 := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro hX
    have he := symplectic_compact_eq_Levi X.val hX
    have hA : symplecticLevi X.val.val.toBlocks₁₁ ∈ quaternionicSymplecticRealLie ε := he ▸ X.property
    exact ⟨⟨X.val.val.toBlocks₁₁, (quaternionicSiegelLie_mem_iff ε hε _).mp hA⟩, Subtype.ext he.symm⟩

abbrev quaternionicSiegelRealLie (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    LieSubalgebra ℝ (quaternionicSymplecticRealLie ε) :=
  (quaternionicUnitarySiegelLieHom ε hε).range

def quaternionicSiegelRealLieEquiv (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    unitarySignatureLie (Matrix.diagonal ε) ≃ₗ⁅ℝ⁆ quaternionicSiegelRealLie ε hε :=
  (quaternionicUnitarySiegelLieHom ε hε).equivRangeOfInjective
    (quaternionicUnitarySiegelLieHom_injective ε hε)

end ClassicalFPP.SectionFive
