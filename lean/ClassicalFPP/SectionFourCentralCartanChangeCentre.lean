import ClassicalFPP.EnvelopingPolynomialConjugation
import ClassicalFPP.SectionFourCentralCartanChangeMatrix
import ClassicalFPP.SectionFourCentralCartanChangeLevi

/-! The mixed Cartan change acts trivially on the ambient and fine-Levi centres. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- Every product of three elementary conjugations in a faithful
associative realization induces a Lie automorphism fixing the centre. -/
theorem exists_centreFixed_three_shear_conjugation
    {L R : Type*} [LieRing L] [LieAlgebra ℂ L] [Ring R] [Algebra ℂ R]
    (e : L →ₗ⁅ℂ⁆ R) (he : Function.Injective e) (Y₁ Y₂ Y₃ : L)
    (h₁ : e Y₁ * e Y₁ = 0) (h₂ : e Y₂ * e Y₂ = 0) (h₃ : e Y₃ * e Y₃ = 0) :
    let A := (1 + e Y₁) * (1 + e Y₂) * (1 + e Y₃)
    let B := (1 - e Y₃) * (1 - e Y₂) * (1 - e Y₁)
    A * B = 1 ∧ ∃ f : L ≃ₗ⁅ℂ⁆ L, (∀ X, e (f X) = A * e X * B) ∧
      ∀ z : Subalgebra.center ℂ (U L), inc f.toLieHom z.val = z.val := by
  obtain ⟨f₁, hf₁, hz₁⟩ := exists_squareZeroLieConjugation e he Y₁ h₁
  obtain ⟨f₂, hf₂, hz₂⟩ := exists_squareZeroLieConjugation e he Y₂ h₂
  obtain ⟨f₃, hf₃, hz₃⟩ := exists_squareZeroLieConjugation e he Y₃ h₃
  let S (Y : L) : R := 1 + e Y
  let T (Y : L) : R := 1 - e Y
  let A := S Y₁ * S Y₂ * S Y₃
  let B := T Y₃ * T Y₂ * T Y₁
  have hST (Y : L) (hY : e Y * e Y = 0) : S Y * T Y = 1 := by
    simp only [S, T, mul_sub, add_mul, one_mul, mul_one, hY]
    abel
  have hAB : A * B = 1 := by
    calc
      A * B = S Y₁ * S Y₂ * (S Y₃ * T Y₃) * T Y₂ * T Y₁ := by
        simp only [A, B, mul_assoc]
      _ = S Y₁ * (S Y₂ * T Y₂) * T Y₁ := by
        rw [hST Y₃ h₃, mul_one, mul_assoc (S Y₁) (S Y₂) (T Y₂)]
      _ = 1 := by rw [hST Y₂ h₂, mul_one, hST Y₁ h₁]
  let f := f₃.trans (f₂.trans f₁)
  refine ⟨hAB, f, fun X ↦ ?_, fun z ↦ ?_⟩
  · change e (f₁ (f₂ (f₃ X))) = A * e X * B
    rw [hf₁, hf₂, hf₃]
    simp only [A, B, S, T, mul_assoc]
  have h : f.toLieHom = f₁.toLieHom.comp (f₂.toLieHom.comp f₃.toLieHom) :=
    LieHom.ext fun _ ↦ rfl
  rw [h, TauCeti.UniversalEnvelopingAlgebra.map_comp, TauCeti.UniversalEnvelopingAlgebra.map_comp]
  change inc f₁.toLieHom (inc f₂.toLieHom (inc f₃.toLieHom z.val)) = z.val
  rw [hz₃ z, hz₂ z, hz₁ z]

private theorem envelopingCentre_of_three_shears
    {L R : Type*} [LieRing L] [LieAlgebra ℂ L] [Ring R] [Algebra ℂ R]
    (e : L →ₗ⁅ℂ⁆ R) (he : Function.Injective e) (Y₁ Y₂ Y₃ : L)
    (h₁ : e Y₁ * e Y₁ = 0) (h₂ : e Y₂ * e Y₂ = 0) (h₃ : e Y₃ * e Y₃ = 0)
    (f : L ≃ₗ⁅ℂ⁆ L)
    (hf : ∀ X,
      let A := (1 + e Y₁) * (1 + e Y₂) * (1 + e Y₃)
      e (f X) * A = A * e X)
    (z : Subalgebra.center ℂ (U L)) : inc f.toLieHom z.val = z.val := by
  let A := (1 + e Y₁) * (1 + e Y₂) * (1 + e Y₃)
  let B := (1 - e Y₃) * (1 - e Y₂) * (1 - e Y₁)
  obtain ⟨hAB, f', hf', hz⟩ := exists_centreFixed_three_shear_conjugation e he Y₁ Y₂ Y₃ h₁ h₂ h₃
  have h : f.toLieHom = f'.toLieHom := by
    apply LieHom.ext
    intro X
    apply he
    change e (f X) = e (f' X)
    calc
      _ = (e (f X) * A) * B := by rw [mul_assoc, hAB, mul_one]
      _ = (A * e X) * B := congrArg (fun W : R ↦ W * B) (hf X)
      _ = _ := (hf' X).symm
  rw [h]
  exact hz z

private theorem envelopingCentre_of_symplectic_shears
    {n : ℕ} {l : Type*} [LieRing l] [LieAlgebra ℂ l]
    (e : l →ₗ⁅ℂ⁆ Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (he : Function.Injective e) (B : Matrix (Fin n) (Fin n) ℂ) (hB : B * B = 1)
    (upper lower : ℂ → l)
    (hu : ∀ t, e (upper t) = Matrix.fromBlocks 0 (t • B) 0 0)
    (hl : ∀ t, e (lower t) = Matrix.fromBlocks 0 0 (t • B) 0)
    (F : l ≃ₗ⁅ℂ⁆ l)
    (hF : ∀ X, e (F X) * mixedCartanChangeInNative B = mixedCartanChangeInNative B * e X)
    (z : Subalgebra.center ℂ (U l)) : inc F.toLieHom z.val = z.val := by
  have hu2 (t : ℂ) : e (upper t) * e (upper t) = 0 := by
    rw [hu t]
    simp [Matrix.fromBlocks_multiply]
  have hl2 (t : ℂ) : e (lower t) * e (lower t) = 0 := by
    rw [hl t]
    simp [Matrix.fromBlocks_multiply]
  have hU (t : ℂ) : 1 + e (upper t) = Matrix.fromBlocks 1 (t • B) 0 1 := by
    rw [hu t, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
    simp
  have hD (t : ℂ) : 1 + e (lower t) = Matrix.fromBlocks 1 0 (t • B) 1 := by
    rw [hl t, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
    simp
  let a : ℂ := 2 * Complex.I * RealMixedCartan.coefficient
  let b : ℂ := -Complex.I * RealMixedCartan.coefficient
  let d : ℂ := -Complex.I * RealMixedCartan.coefficient / 2
  let x := (a - 1) / b
  let y := (d - 1) / b
  have hA : (1 + e (upper x)) * (1 + e (lower b)) * (1 + e (upper y)) =
      mixedCartanChangeInNative B := by
    rw [hU x, hD b, hU y]
    exact (mixedCartanChangeInNative_shears B hB).symm
  refine envelopingCentre_of_three_shears e he (upper x) (lower b) (upper y)
    (hu2 x) (hl2 b) (hu2 y) F ?_ z
  intro X
  dsimp only
  rw [hA]
  exact hF X

private theorem centralPairedComplexMatrix_square {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) :
    let B := (centralPairedMatrix s hs).map Complex.ofRealHom
    B * B = 1 := by
  simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
    congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.map Complex.ofRealHom)
      (centralPairedMatrix_square s hs)

private def centralPairedComplexSymmetric {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) :
    symmetricMatrices (Fin n) :=
  ⟨(centralPairedMatrix s hs).map Complex.ofRealHom, by
    change ((centralPairedMatrix s hs).map Complex.ofRealHom).transpose = _
    rw [← Matrix.transpose_map, centralPairedMatrix_transpose]⟩

/-- The ambient native-to-mixed Cartan comparison fixes the enveloping
centre, by the same three square-zero shears as the fine-Levi comparison. -/
theorem centralNativeFullCartanAmbientEquiv_fixes_centre
    {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
    (z : Subalgebra.center ℂ (U (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ))) :
    inc (centralNativeFullCartanAmbientEquiv s hs).toLieHom z.val = z.val := by
  let N := (originalNativeSymplecticMatrixCoordinates n).lie
  let e := (LieAlgebra.Symplectic.sp (Fin n) ℂ).incl.comp N.toLieHom
  let B := centralPairedComplexSymmetric s hs
  let upper (t : ℂ) := N.symm (symplecticUpper (t • B))
  let lower (t : ℂ) := N.symm (symplecticLower (t • B))
  have hu (t : ℂ) : e (upper t) = Matrix.fromBlocks 0 (t • B.val) 0 0 :=
    congrArg Subtype.val (N.apply_symm_apply (symplecticUpper (t • B)))
  have hl (t : ℂ) : e (lower t) = Matrix.fromBlocks 0 0 (t • B.val) 0 :=
    congrArg Subtype.val (N.apply_symm_apply (symplecticLower (t • B)))
  exact envelopingCentre_of_symplectic_shears e (Subtype.val_injective.comp N.injective)
    B.val (centralPairedComplexMatrix_square s hs) upper lower hu hl
    (centralNativeFullCartanAmbientEquiv s hs)
    (centralNativeFullCartanAmbientEquiv_matrix_intertwining s hs) z

section NativeMatrices

variable {n : ℕ} (c : Fin n → ℝ)
local notation "L" => originalRotationLeviLie n c
local notation "M" => Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).lie
local notation "sp" => LieAlgebra.Symplectic.sp (Fin n) ℂ
local notation "D" => Matrix.diagonal (fun i ↦ (c i : ℂ))

/-- The defining matrix representation of the original fine Levi. -/
def fineLeviNativeMatrix : L →ₗ⁅ℂ⁆ M :=
  (sp).incl.comp ((N).toLieHom.comp (L).incl)

private def fineLeviElementOfCentralizingMatrix (X : sp) (hX : ⁅symplecticLevi D, X⁆ = 0) : L :=
  ⟨(N).symm X, by
    apply (originalNativeParameterElement_centralizer n c ((N).symm X)).mp
    apply (N).injective
    change (N) ⁅originalNativeParameterElement n c, (N).symm X⁆ = (N) 0
    calc
      _ = ⁅(N) (originalNativeParameterElement n c), (N) ((N).symm X)⁆ := (N).map_lie _ _
      _ = ⁅symplecticLevi D, X⁆ := by
        rw [originalNativeParameterElement_coordinates, (N).apply_symm_apply]
      _ = (N) 0 := hX.trans (map_zero (N)).symm⟩

private theorem fineLeviNativeMatrix_centralizingMatrix (X : sp) (hX : ⁅symplecticLevi D, X⁆ = 0) :
    fineLeviNativeMatrix c (fineLeviElementOfCentralizingMatrix c X hX) = X.val :=
  congrArg (fun Y : sp ↦ Y.val) ((N).apply_symm_apply X)

private theorem envelopingCentre_of_mixed_shears (B : symmetricMatrices (Fin n))
    (hB : B.val * B.val = 1) (hBc : B.val * D = -(D * B.val))
    (F : L ≃ₗ⁅ℂ⁆ L)
    (hF : ∀ X : L, fineLeviNativeMatrix c (F X) * mixedCartanChangeInNative B.val =
      mixedCartanChangeInNative B.val * fineLeviNativeMatrix c X)
    (z : Subalgebra.center ℂ (U L)) : inc F.toLieHom z.val = z.val := by
  let e := fineLeviNativeMatrix c
  have he : Function.Injective e :=
    Subtype.val_injective.comp ((N).injective.comp Subtype.val_injective)
  have hscale (t : ℂ) : (t • B).val * D = -(D * (t • B).val) := by
    change (t • B.val) * D = -(D * (t • B.val))
    rw [Matrix.smul_mul, hBc, Matrix.mul_smul, smul_neg]
  let upper (t : ℂ) : L := fineLeviElementOfCentralizingMatrix c (symplecticUpper (t • B))
    (symplecticShears_centralize_diagonal (fun i ↦ (c i : ℂ)) (t • B) (hscale t)).1
  let lower (t : ℂ) : L := fineLeviElementOfCentralizingMatrix c (symplecticLower (t • B))
    (symplecticShears_centralize_diagonal (fun i ↦ (c i : ℂ)) (t • B) (hscale t)).2
  have hu (t : ℂ) : e (upper t) = Matrix.fromBlocks 0 (t • B.val) 0 0 :=
    fineLeviNativeMatrix_centralizingMatrix c (symplecticUpper (t • B)) _
  have hl (t : ℂ) : e (lower t) = Matrix.fromBlocks 0 0 (t • B.val) 0 :=
    fineLeviNativeMatrix_centralizingMatrix c (symplecticLower (t • B)) _
  exact envelopingCentre_of_symplectic_shears e he B.val hB upper lower hu hl F hF z


/-- Conjugation by the product of the upper, lower and upper
square-zero shears, including the inverse of their product. -/
theorem exists_partial_shear_conjugation
    {L₀ : Type*} [LieRing L₀] [LieAlgebra ℂ L₀]
    (e : L₀ →ₗ⁅ℂ⁆ M) (he : Function.Injective e)
    (B : Matrix (Fin n) (Fin n) ℂ) (X Y : L₀)
    (hX : e X = Matrix.fromBlocks 0 B 0 0)
    (hY : e Y = Matrix.fromBlocks 0 0 (-B) 0)
    (hB : B * B * B = B) :
    let W := Matrix.fromBlocks (1 - B * B) B (-B) (1 - B * B)
    ∃ W' : M, W * W' = 1 ∧ ∃ f : L₀ ≃ₗ⁅ℂ⁆ L₀,
      (∀ V, e (f V) * W = W * e V) ∧
      ∀ z : Subalgebra.center ℂ (U L₀), inc f.toLieHom z.val = z.val := by
  intro W
  have hX₂ : e X * e X = 0 := by rw [hX]; simp [Matrix.fromBlocks_multiply]
  have hY₂ : e Y * e Y = 0 := by rw [hY]; simp [Matrix.fromBlocks_multiply]
  obtain ⟨hAB, f, hf, hz⟩ :=
    exists_centreFixed_three_shear_conjugation e he X Y X hX₂ hY₂ hX₂
  let W' := (1 - e X) * (1 - e Y) * (1 - e X)
  have hW : (1 + e X) * (1 + e Y) * (1 + e X) = W := by
    rw [hX, hY, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    simp only [W, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      add_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.sub_mul, hB, sub_self, ← sub_eq_add_neg]
    apply Matrix.fromBlocks_inj.mpr
    refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring [hB]
  refine ⟨W', ?_, f, fun V ↦ ?_, hz⟩
  · rwa [← hW]
  rw [← hW, hf]
  have hBA : W' * ((1 + e X) * (1 + e Y) * (1 + e X)) = 1 := by
    have h₁ : (1 - e X) * (1 + e X) = 1 := by noncomm_ring [hX₂]
    have h₂ : (1 - e Y) * (1 + e Y) = 1 := by noncomm_ring [hY₂]
    calc
      _ = (1 - e X) * (1 - e Y) * ((1 - e X) * (1 + e X)) * (1 + e Y) * (1 + e X) := by
        simp only [W', mul_assoc]
      _ = (1 - e X) * ((1 - e Y) * (1 + e Y)) * (1 + e X) := by
        rw [h₁, mul_one]
        simp only [mul_assoc]
      _ = 1 := by rw [h₂, mul_one, h₁]
  rw [mul_assoc, hBA, mul_one]

/-- The partial shears preserving the grading act on the actual fine
Levi and on the ambient algebra by the same matrix conjugation. -/
theorem fineLevi_centreFixed_partial_shears
    (B : symmetricMatrices (Fin n)) (hB : B.val * D = -(D * B.val)) :
    let W := Matrix.fromBlocks (1 - B.val * B.val) B.val (-B.val) (1 - B.val * B.val)
    B.val * B.val * B.val = B.val →
    ∃ (W' : M) (F : (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) ≃ₗ⁅ℂ⁆
        (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)) (f : L ≃ₗ⁅ℂ⁆ L),
      W * W' = 1 ∧
      (∀ X, (N (F X)).val * W = W * (N X).val) ∧
      (∀ X, fineLeviNativeMatrix c (f X) * W = W * fineLeviNativeMatrix c X) ∧
      (∀ X : L, (f X).val = F X.val) ∧
      ∀ z : Subalgebra.center ℂ (U L), inc f.toLieHom z.val = z.val := by
  intro W hcube
  let e := fineLeviNativeMatrix c
  have he : Function.Injective e :=
    Subtype.val_injective.comp ((N).injective.comp Subtype.val_injective)
  let X := fineLeviElementOfCentralizingMatrix c (symplecticUpper B)
    (symplecticShears_centralize_diagonal (fun i ↦ (c i : ℂ)) B hB).1
  have hneg : (-B).val * D = -(D * (-B).val) := by
    change (-B.val) * D = -(D * (-B.val))
    rw [Matrix.neg_mul, Matrix.mul_neg, hB]
  let Y := fineLeviElementOfCentralizingMatrix c (symplecticLower (-B))
    (symplecticShears_centralize_diagonal (fun i ↦ (c i : ℂ)) (-B) hneg).2
  have hX : e X = Matrix.fromBlocks 0 B.val 0 0 :=
    fineLeviNativeMatrix_centralizingMatrix c (symplecticUpper B) _
  have hY : e Y = Matrix.fromBlocks 0 0 (-B.val) 0 :=
    fineLeviNativeMatrix_centralizingMatrix c (symplecticLower (-B)) _
  obtain ⟨W', hW, f, hf, hz⟩ := exists_partial_shear_conjugation e he B.val X Y hX hY hcube
  change W * W' = 1 at hW
  let eG := (sp).incl.comp (N).toLieHom
  have heG : Function.Injective eG := Subtype.val_injective.comp (N).injective
  obtain ⟨_, _, F, hF, _⟩ :=
    exists_partial_shear_conjugation eG heG B.val X.val Y.val hX hY hcube
  refine ⟨W', F, f, hW, hF, hf, fun X ↦ ?_, hz⟩
  apply heG
  have heq : eG (f X).val * W = eG (F X.val) * W := (hf X).trans (hF X.val).symm
  simpa only [mul_assoc, hW, mul_one] using congrArg (fun Zmat ↦ Zmat * W') heq

end NativeMatrices

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (μ : Fin n → ℤ) (hμ : Antitone μ) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "Q" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)

/-- The three shears of the actual Cartan comparison are inner
automorphisms of the fine Levi and fix its full enveloping centre. -/
theorem centralOriginalFineLeviCartanChange_fixes_centre
    (z : Subalgebra.center ℂ (U (Q).l)) :
    inc (centralOriginalFineLeviCartanChange hs hpos μ hμ hlen hform).toLieHom z.val = z.val := by
  let B₀ := centralPairedMatrix s hs
  let B := B₀.map Complex.ofRealHom
  let c := signedContent μ
  let S := centralPairedComplexSymmetric s hs
  have hB : B * B = 1 := centralPairedComplexMatrix_square s hs
  have hBc : B * Matrix.diagonal (fun i ↦ (c i : ℂ)) =
      -(Matrix.diagonal (fun i ↦ (c i : ℂ)) * B) := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.map Complex.ofRealHom)
      (centralPairedMatrix_diagonal_neg s hs c (central_normal_content_paired_neg s hs μ hlen hform))
    simpa only [B, B₀, Matrix.map_mul, Matrix.diagonal_map (map_zero Complex.ofRealHom),
      Complex.ofRealHom_eq_coe, Matrix.map_neg _ (map_neg Complex.ofRealHom)] using h
  refine envelopingCentre_of_mixed_shears c S hB hBc
    (centralOriginalFineLeviCartanChange hs hpos μ hμ hlen hform) ?_ z
  intro X
  let N := (originalNativeSymplecticMatrixCoordinates n).lie
  let F := centralOriginalFineLeviCartanChange hs hpos μ hμ hlen hform
  change (N (F X).val).val * mixedCartanChangeInNative B =
    mixedCartanChangeInNative B * (N X.val).val
  have hF : (F X).val = centralNativeFullCartanAmbientEquiv s hs X.val :=
    LieEquiv.ofSubalgebras_apply _ _ _ _ _
  rw [hF]
  exact centralNativeFullCartanAmbientEquiv_matrix_intertwining s hs X.val

end ClassicalFPP.SectionFour
