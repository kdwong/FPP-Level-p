import ClassicalFPP.SectionFourCentralCartanChangeCentre
import Mathlib.GroupTheory.Perm.Sign

/-! Inner representatives for signed permutations of the native Cartan. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxHeartbeats 750000

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "sp" => LieAlgebra.Symplectic.sp (Fin n) ℂ
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "Mat" => Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).lie
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
local notation "𝔱" => originalNativeFullCartan n
local notation "c" => originalNativeFullCartanCoordinates n
local notation "diag" => fun v : Fin n → ℂ ↦ Matrix.diagonal (nativeSignedDiagonal v)

private def nativeMatrixEmbedding : g →ₗ⁅ℂ⁆ Mat := (sp).incl.comp (N).toLieHom

local notation "ιM" => nativeMatrixEmbedding n

private theorem nativeMatrixEmbedding_injective : Function.Injective (ιM) :=
  Subtype.val_injective.comp (N).injective

private def nativeCartanLift (f : (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  ∃ F : g ≃ₗ⁅ℂ⁆ g,
    (∀ v : Fin n → ℂ, F ((c).symm v).val = ((c).symm (f v)).val) ∧
      ∀ z : Z, envelopingCenterMapOfLieEquiv F z = z

/-- A three-shear conjugation induces the prescribed action on the
native Cartan whenever its matrix has the corresponding diagonal
intertwining identity. -/
private theorem nativeCartanLift_of_three_shears
    (Y₁ Y₂ Y₃ : g) (h₁ : (ιM) Y₁ * (ιM) Y₁ = 0)
    (h₂ : (ιM) Y₂ * (ιM) Y₂ = 0) (h₃ : (ιM) Y₃ * (ιM) Y₃ = 0)
    (f : (Fin n → ℂ) → (Fin n → ℂ))
    (hf : ∀ v : Fin n → ℂ,
      let A := (1 + (ιM) Y₁) * (1 + (ιM) Y₂) * (1 + (ιM) Y₃)
      (diag) (f v) * A = A * (diag) v) :
    nativeCartanLift n f := by
  let A := (1 + (ιM) Y₁) * (1 + (ιM) Y₂) * (1 + (ιM) Y₃)
  let B := (1 - (ιM) Y₃) * (1 - (ιM) Y₂) * (1 - (ιM) Y₁)
  obtain ⟨hAB, F, hF, hZ⟩ :=
    exists_centreFixed_three_shear_conjugation (ιM) (nativeMatrixEmbedding_injective n)
      Y₁ Y₂ Y₃ h₁ h₂ h₃
  have hd (v : Fin n → ℂ) : (ιM) ((c).symm v).val = (diag) v := by
    change (N ((c).symm v).val).val = _
    rw [originalNativeFullCartan_matrix, LinearEquiv.apply_symm_apply]
  refine ⟨F, fun v ↦ (nativeMatrixEmbedding_injective n) ?_, fun z ↦ Subtype.ext ?_⟩
  · rw [hF, hd, hd]
    change A * (diag) v * B = (diag) (f v)
    rw [← hf v, mul_assoc, hAB, mul_one]
  · change (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ F).toAlgHom z.val = z.val
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom]
    exact hZ z

private theorem nativeCartanLift_comp
    (f f' : (Fin n → ℂ) → (Fin n → ℂ))
    (h : nativeCartanLift n f) (h' : nativeCartanLift n f') :
    nativeCartanLift n (f' ∘ f) := by
  obtain ⟨F, hF, hZ⟩ := h
  obtain ⟨F', hF', hZ'⟩ := h'
  refine ⟨F.trans F', fun v ↦ ?_, fun z ↦ Subtype.ext ?_⟩
  · change F' (F ((c).symm v).val) = ((c).symm (f' (f v))).val
    rw [hF, hF']
  · change TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (F.trans F') z.val = z.val
    rw [← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_trans, AlgEquiv.trans_apply]
    have h₁ := congrArg Subtype.val (hZ z)
    have h₂ := congrArg Subtype.val (hZ' z)
    change TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ F z.val = z.val at h₁
    change TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ F' z.val = z.val at h₂
    rw [h₁, h₂]

/-- All the indicated coordinate sign changes have one elementary
symplectic representative fixing the enveloping centre. -/
private theorem nativeCartanLift_sign (b : Fin n → Bool) :
    nativeCartanLift n (fun v i ↦ if b i then -v i else v i) := by
  let p (i : Fin n) : ℂ := if b i then 1 else 0
  let P : M := Matrix.diagonal p
  let Q : symmetricMatrices (Fin n) := ⟨P, Matrix.diagonal_transpose _⟩
  let Y₁ := (N).symm (symplecticUpper Q)
  let Y₂ := (N).symm (symplecticLower (-Q))
  have hU : (ιM) Y₁ = Matrix.fromBlocks 0 P 0 0 :=
    congrArg Subtype.val ((N).apply_symm_apply (symplecticUpper Q))
  have hL : (ιM) Y₂ = Matrix.fromBlocks 0 0 (-P) 0 :=
    congrArg Subtype.val ((N).apply_symm_apply (symplecticLower (-Q)))
  have h₁ : (ιM) Y₁ * (ιM) Y₁ = 0 := by rw [hU]; simp [Matrix.fromBlocks_multiply]
  have h₂ : (ιM) Y₂ * (ιM) Y₂ = 0 := by rw [hL]; simp [Matrix.fromBlocks_multiply]
  apply nativeCartanLift_of_three_shears n Y₁ Y₂ Y₁ h₁ h₂ h₁
  intro v
  let v' (i : Fin n) := if b i then -v i else v i
  have hP : P * P = P := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    cases hb : b i <;> simp [p, hb]
  have hPP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hA : (1 + (ιM) Y₁) * (1 + (ιM) Y₂) * (1 + (ιM) Y₁) =
      Matrix.fromBlocks (1 - P) P (-P) (1 - P) := by
    rw [hU, hL, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, zero_add,
      add_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, hP, hPP,
      zero_sub, neg_add_eq_sub, ← sub_eq_add_neg]
  have hd (i : Fin n) : v' i * (1 - p i) = (1 - p i) * v i := by
    cases hb : b i <;> simp [v', p, hb]
  have hp (i : Fin n) : v' i * p i = -(p i * v i) := by
    cases hb : b i <;> simp [v', p, hb]
  have h1 : Matrix.diagonal v' * (1 - P) = (1 - P) * Matrix.diagonal v := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext hd)
  have h2 : Matrix.diagonal v' * P = -(P * Matrix.diagonal v) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_neg]
    exact congrArg Matrix.diagonal (funext hp)
  change Matrix.diagonal (nativeSignedDiagonal v') * ((1 + (ιM) Y₁) * (1 + (ιM) Y₂) * (1 + (ιM) Y₁)) =
    ((1 + (ιM) Y₁) * (1 + (ιM) Y₂) * (1 + (ιM) Y₁)) * Matrix.diagonal (nativeSignedDiagonal v)
  rw [hA, ← symplecticLevi_diagonal_matrix, ← symplecticLevi_diagonal_matrix]
  change symplecticLeviMatrix (Matrix.diagonal v') * _ = _ * symplecticLeviMatrix (Matrix.diagonal v)
  simp only [symplecticLeviMatrix, Matrix.fromBlocks_multiply, Matrix.diagonal_transpose,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_neg,
    Matrix.neg_mul, h1, h2, neg_neg, neg_zero]

/-- The two elementary matrices in a short-root copy of `SL₂` give
the transposition on the original Cartan. -/
private theorem nativeCartanLift_swap (i j : Fin n) (hij : i ≠ j) :
    nativeCartanLift n (fun v ↦ v ∘ Equiv.swap i j) := by
  let E : M := Matrix.single i j 1
  let F : M := Matrix.single j i 1
  let P : M := Matrix.single i i 1
  let Q : M := Matrix.single j j 1
  let Y₁ := (N).symm (symplecticLevi E)
  let Y₂ := (N).symm (symplecticLevi (-F))
  have hU : (ιM) Y₁ = Matrix.fromBlocks E 0 0 (-F) := by
    change (N ((N).symm (symplecticLevi E))).val = _
    rw [(N).apply_symm_apply]
    change symplecticLeviMatrix E = _
    simp [E, F, symplecticLeviMatrix, Matrix.transpose_single]
  have hL : (ιM) Y₂ = Matrix.fromBlocks (-F) 0 0 E := by
    change (N ((N).symm (symplecticLevi (-F)))).val = _
    rw [(N).apply_symm_apply]
    change symplecticLeviMatrix (-F) = _
    simp [E, F, symplecticLeviMatrix, Matrix.transpose_single]
  have hEE : E * E = 0 := Matrix.single_mul_single_of_ne 1 i j i hij.symm 1
  have hFF : F * F = 0 := Matrix.single_mul_single_of_ne 1 j i j hij 1
  have h₁ : (ιM) Y₁ * (ιM) Y₁ = 0 := by
    rw [hU]
    simp [Matrix.fromBlocks_multiply, hEE, hFF]
  have h₂ : (ιM) Y₂ * (ιM) Y₂ = 0 := by
    rw [hL]
    simp [Matrix.fromBlocks_multiply, hEE, hFF]
  apply nativeCartanLift_of_three_shears n Y₁ Y₂ Y₁ h₁ h₂ h₁
  intro v
  let T : M := 1 - P - Q + E - F
  have hEF : E * F = P := by simp [E, F, P, Matrix.single_mul_single_same]
  have hFE : F * E = Q := by simp [E, F, Q, Matrix.single_mul_single_same]
  have hPE : P * E = E := by simp [P, E, Matrix.single_mul_single_same]
  have hQF : Q * F = F := by simp [Q, F, Matrix.single_mul_single_same]
  have hA₁ : (1 + E) * (1 - F) * (1 + E) = T := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hEF, hFE, hEE, hPE, add_zero]
    dsimp [T]
    abel
  have hA₂ : (1 - F) * (1 + E) * (1 - F) = T := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hEF, hFE, hFF, hQF, sub_zero]
    dsimp [T]
    abel
  have hA : (1 + (ιM) Y₁) * (1 + (ιM) Y₂) * (1 + (ιM) Y₁) =
      Matrix.fromBlocks T 0 0 T := by
    rw [hU, hL, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add,
      add_zero, ← sub_eq_add_neg, hA₁, hA₂]
  have ht : Matrix.diagonal (v ∘ Equiv.swap i j) * T = T * Matrix.diagonal v := by
    ext k l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hkl : Equiv.swap i j k = l
    · rw [Function.comp_apply, hkl, mul_comm]
    have htkl : T k l = 0 := by
      by_cases hki : k = i
      · subst k
        rw [Equiv.swap_apply_left] at hkl
        simp [T, E, F, P, Q, Matrix.single_apply, Matrix.one_apply, hij.symm, hkl]
      by_cases hkj : k = j
      · subst k
        rw [Equiv.swap_apply_right] at hkl
        simp [T, E, F, P, Q, Matrix.single_apply, Matrix.one_apply, hij, hkl]
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj] at hkl
      simp [T, E, F, P, Q, Matrix.single_apply, Ne.symm hki, Ne.symm hkj, hkl]
    rw [htkl, mul_zero, zero_mul]
  change Matrix.diagonal (nativeSignedDiagonal (v ∘ Equiv.swap i j)) * ((1 + (ιM) Y₁) * (1 + (ιM) Y₂) * (1 + (ιM) Y₁)) =
    ((1 + (ιM) Y₁) * (1 + (ιM) Y₂) * (1 + (ιM) Y₁)) * Matrix.diagonal (nativeSignedDiagonal v)
  rw [hA, ← symplecticLevi_diagonal_matrix, ← symplecticLevi_diagonal_matrix]
  change symplecticLeviMatrix (Matrix.diagonal (v ∘ Equiv.swap i j)) * _ = _ * symplecticLeviMatrix (Matrix.diagonal v)
  simp only [symplecticLeviMatrix, Matrix.fromBlocks_multiply, Matrix.diagonal_transpose,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_neg,
    Matrix.neg_mul, ht, neg_zero]

private theorem nativeCartanLift_perm (σ : Equiv.Perm (Fin n)) :
    nativeCartanLift n (fun v ↦ v ∘ σ) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    refine ⟨LieEquiv.refl, fun _ ↦ rfl, fun z ↦ Subtype.ext ?_⟩
    change TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ LieEquiv.refl z.val = z.val
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_refl] <;> rfl
  | swap_mul σ i j hij ih =>
    exact nativeCartanLift_comp n (fun v ↦ v ∘ Equiv.swap i j) (fun v ↦ v ∘ σ)
      (nativeCartanLift_swap n i j hij) ih

/-- Signed permutations of the native coordinates have inner
representatives on the original Lie algebra, preserving the centre. -/
theorem exists_nativeCartan_signedPermutation (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool) :
    ∃ F : g ≃ₗ⁅ℂ⁆ g,
      (∀ v : Fin n → ℂ,
        F ((c).symm v).val = ((c).symm (fun i ↦ if b i then -(v (σ i)) else v (σ i))).val) ∧
      ∀ z : Z, envelopingCenterMapOfLieEquiv F z = z :=
  nativeCartanLift_comp n (fun v ↦ v ∘ σ) (fun v i ↦ if b i then -v i else v i)
    (nativeCartanLift_perm n σ) (nativeCartanLift_sign n b)

end ClassicalFPP.SectionFour
