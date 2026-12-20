import ClassicalFPP.SectionFourLemma47RationalCompactProduct
import ClassicalFPP.ComplexPointFamily

/-! Real points of the compact split stabilizer. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

variable {n : ℕ} (d : Fin n → ℝ)
local notation "I" => Fin n ⊕ Fin n
local notation "O" => lemma47SplitCompactCoordinate d
local notation "A" => ℂ ⊗[ℝ] O
local notation "f" => Complex.ofRealHom

/-- A complex point whose defining matrix is real is the complexification
of a real point of the compact split stabilizer. -/
theorem lemma47SplitCompactPoint_of_real_matrix
    (p : A →ₐ[ℂ] ℂ) (X : Matrix I I ℝ)
    (hX : (lemma47SplitCompactPointsEquiv d p).val = X.map f) :
    ∃ q : O →ₐ[ℝ] ℝ, complexPoint O q = p := by
  have hinj : Function.Injective (fun M : Matrix I I ℝ ↦ M.map f) := by
    intro M N h
    exact Matrix.ext fun i j ↦ Complex.ofReal_injective (congrArg (fun Y : Matrix I I ℂ ↦ Y i j) h)
  have hJ : (Matrix.J (Fin n) ℝ).map f = Matrix.J (Fin n) ℂ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, apply_ite]
  have hp := (lemma47SplitCompactPointsEquiv d p).property
  rw [hX] at hp
  have hsymp : X ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    apply SymplecticGroup.mem_iff'.mpr
    apply hinj
    simpa only [Matrix.map_mul, Matrix.transpose_map, hJ] using
      (SymplecticGroup.mem_iff'.mp hp.1)
  have hO : X.transpose * X = 1 := by
    apply hinj
    simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_one _ (map_zero f) (map_one f)] using hp.2.1
  let D := (lemma47OriginalSplitElement d).val
  have hD : (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)).val =
      D.map f := by
    rw [symplecticComplexification_tmul, one_smul]
    rfl
  have hc : Commute X D := by
    apply hinj
    have hm : (D.map f).map (algebraMap ℂ ℂ) = D.map f := by
      ext i j
      simp
    have hc' := hp.2.2.eq
    rw [hD, hm] at hc'
    simpa only [Matrix.map_mul] using hc'
  have hForm : toSymplecticBlocks n ℝ ((lemma47SplitForm d).map (algebraMap ℝ ℝ)) = D := by
    simp [Algebra.algebraMap_self, lemma47SplitForm, D]
  have hF := (orthogonal_preserves_form_iff_commute X D hO).mpr hc
  let q := lemma47SplitCompactEval d X hsymp hO (hForm.symm ▸ hF)
  refine ⟨q, (lemma47SplitCompactPointsEquiv d).injective (Subtype.ext ?_)⟩
  rw [hX, lemma47SplitCompactPointsEquiv_matrix]
  have hq := lemma47SplitCompactEval_matrix d X hsymp hO (hForm.symm ▸ hF)
  ext i j
  have hij := congrArg (fun M : Matrix I I ℝ ↦ M i j) hq
  simp only [Matrix.map_apply] at hij
  change complexPoint O q ((1 : ℂ) ⊗ₜ[ℝ] _) = (X i j : ℂ)
  simpa only [complexPoint_tmul, one_mul, q] using congrArg (fun x : ℝ ↦ (x : ℂ)) hij

/-- If each block of a product point has a real defining matrix, then the
point belongs to the actual real compact split stabilizer. -/
theorem lemma47SplitCompactPoint_of_real_blocks
    {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
    (L : J → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (e : Z ⊕ Sigma L ≃ Fin n)
    (t : J → ℝ) (ht : ∀ i, 0 < t i) (hinj : Function.Injective t)
    (p : ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis L e t) →ₐ[ℂ] ℂ) :
    let a := lemma47SplitCompactBlockPointsEquiv L e t ht hinj p
    (∃ Y : Matrix (Z ⊕ Z) (Z ⊕ Z) ℝ, a.val.1.val = Y.map f) →
    (∀ i, ∃ X : Matrix (L i) (L i) ℝ, (a.val.2 i).val = X.map f) →
    ∃ q : lemma47SplitCompactCoordinate (lemma47SplitAxis L e t) →ₐ[ℝ] ℝ,
      complexPoint _ q = p := by
  classical
  intro a hY hZ
  obtain ⟨Y, hY⟩ := hY
  choose B hB using hZ
  let X := Matrix.fromBlocks Y 0 0
    (Matrix.fromBlocks (Matrix.blockDiagonal' B) 0 0 (Matrix.blockDiagonal' B))
  let E (S : Type) [CommRing S] := SectionFive.quaternionicCompactBlockCoordinatesRing Z (Sigma L) S
  let F (S : Type) [CommRing S] := symplecticCoordinateReindex (S := S) e
  let Z₀ := (F ℝ) ((E ℝ).symm X)
  apply lemma47SplitCompactPoint_of_real_matrix _ p Z₀
  apply (F ℂ).symm.injective
  apply (E ℂ).injective
  have htranspose (i : J) : ((a.val.2 i)⁻¹).val.transpose = (a.val.2 i).val := by
    let g := a.val.2 i
    have ho : g.val.transpose * g.val = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (a.property.2 i)
    have hgi : g.val * (g⁻¹).val = 1 := g.val_inv
    have h : (g⁻¹).val = g.val.transpose := by
      calc
        (g⁻¹).val = (g.val.transpose * g.val) * (g⁻¹).val := by rw [ho, one_mul]
        _ = g.val.transpose := by rw [mul_assoc, hgi, mul_one]
    rw [h, Matrix.transpose_transpose]
  have hZ₀ : Z₀.map f = (F ℂ) ((E ℂ).symm (X.map f)) := rfl
  rw [hZ₀, (F ℂ).symm_apply_apply]
  rw [lemma47SplitCompactBlockPointsEquiv_blockMatrix L e t ht hinj p, (E ℂ).apply_symm_apply]
  change Matrix.fromBlocks a.val.1.val 0 0
    (Matrix.fromBlocks (Matrix.blockDiagonal' fun i ↦ (a.val.2 i).val) 0 0
      (Matrix.blockDiagonal' fun i ↦ ((a.val.2 i)⁻¹).val.transpose)) = X.map f
  simp only [X, Matrix.fromBlocks_map, Matrix.blockDiagonal'_map _ _ (map_zero f),
    Matrix.map_zero _ (map_zero f), hY, hB, htranspose]

end ClassicalFPP.SectionFour
