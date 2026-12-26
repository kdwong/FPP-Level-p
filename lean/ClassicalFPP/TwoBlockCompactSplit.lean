import ClassicalFPP.OrthogonalAdjointTrace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix

namespace ClassicalFPP.MatrixNormalization

attribute [local instance] LieRing.ofAssociativeRing
attribute [local simp] Matrix.toBlocks₁₁ Matrix.toBlocks₁₂ Matrix.toBlocks₂₁ Matrix.toBlocks₂₂

variable {𝕜 A D : Type*} [Field 𝕜] [Fintype A] [DecidableEq A]
  [Fintype D] [DecidableEq D]

private def blockWeight (i : A ⊕ D) : ℤ := -i.elim (fun _ ↦ 1) (fun _ ↦ 0)

local notation "Mat" => Matrix (A ⊕ D) (A ⊕ D) 𝕜
local notation "P" => Matrix.blockTriangularSubalgebra 𝕜 𝕜 (blockWeight (A := A) (D := D))
local notation "S[" T "]" => ↥(LieAlgebra.Orthogonal.so (T) 𝕜)
local notation "N" => S[A] × S[D]
local notation "W" => Matrix D A 𝕜
local notation "K" => S[A ⊕ D]

private def upperPart : Mat →ₗ[𝕜] P where
  toFun X := ⟨Matrix.fromBlocks X.toBlocks₁₁ (X.toBlocks₁₂ + X.toBlocks₂₁ᵀ) 0 X.toBlocks₂₂, by
    rintro (i|i) (j|j) h <;> simp_all [blockWeight]⟩
  map_add' X Y := by
    apply Subtype.ext
    ext i j
    cases i <;> cases j <;> simp <;> ring
  map_smul' c X := by
    apply Subtype.ext
    ext i j
    cases i <;> cases j <;> simp <;> ring

private def offDiagonalSkew : W →ₗ[𝕜] K where
  toFun C := ⟨Matrix.fromBlocks 0 (-Cᵀ) C 0, (LieAlgebra.Orthogonal.mem_so _ _ _).mpr (by
    ext i j
    cases i <;> cases j <;> simp)⟩
  map_add' C E := by
    apply Subtype.ext
    ext i j
    cases i <;> cases j <;> simp <;> ring
  map_smul' c C := by
    apply Subtype.ext
    ext i j
    cases i <;> cases j <;> simp

private def diagonalSkew : N →ₗ[𝕜] K where
  toFun X := ⟨Matrix.fromBlocks X.1.val 0 0 X.2.val, (LieAlgebra.Orthogonal.mem_so _ _ _).mpr (by
    have hA := (LieAlgebra.Orthogonal.mem_so A 𝕜 _).mp X.1.property
    have hD := (LieAlgebra.Orthogonal.mem_so D 𝕜 _).mp X.2.property
    rw [Matrix.fromBlocks_transpose, hA, hD]
    ext i j
    cases i <;> cases j <;> simp)⟩
  map_add' X Y := by
    apply Subtype.ext
    ext i j
    cases i <;> cases j <;> simp
  map_smul' c X := by
    apply Subtype.ext
    ext i j
    cases i <;> cases j <;> simp

private def lowerPart : Mat →ₗ[𝕜] W where
  toFun X := X.toBlocks₂₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def compactLowerPart : K →ₗ[𝕜] W :=
  lowerPart.comp (LieAlgebra.Orthogonal.so (A ⊕ D) 𝕜).incl.toLinearMap

private def compactDiagonalPart : K →ₗ[𝕜] N := by
  let rA : K →ₗ[𝕜] S[A] :=
    { toFun := fun X ↦ ⟨X.val.toBlocks₁₁, (LieAlgebra.Orthogonal.mem_so _ _ _).mpr (by
        ext i j
        exact congrArg (fun M : Mat ↦ M (.inl i) (.inl j))
          ((LieAlgebra.Orthogonal.mem_so _ _ _).mp X.property))⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let rD : K →ₗ[𝕜] S[D] :=
    { toFun := fun X ↦ ⟨X.val.toBlocks₂₂, (LieAlgebra.Orthogonal.mem_so _ _ _).mpr (by
        ext i j
        exact congrArg (fun M : Mat ↦ M (.inr i) (.inr j))
          ((LieAlgebra.Orthogonal.mem_so _ _ _).mp X.property))⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  exact rA.prod rD

/-- The literal two-block parabolic and compact splittings, with the zero
compressed bracket required by the original compact Haar theorem. -/
theorem exists_twoBlockParabolicCompactSplit :
    ∃ (iN : N →ₗ[𝕜] K) (iW : W →ₗ[𝕜] K) (rP : Mat →ₗ[𝕜] P)
      (rW : Mat →ₗ[𝕜] W) (rN : K →ₗ[𝕜] N) (sW : K →ₗ[𝕜] W),
      (P).val.toLinearMap.comp rP +
        ((LieAlgebra.Orthogonal.so (A ⊕ D) 𝕜).incl.toLinearMap.comp iW).comp rW = LinearMap.id ∧
      iN.comp rN + iW.comp sW = LinearMap.id ∧
      rP.comp (P).val.toLinearMap = LinearMap.id ∧
      rW.comp (LieAlgebra.Orthogonal.so (A ⊕ D) 𝕜).incl.toLinearMap = sW ∧
      (∀ C, rN.comp ((LieAlgebra.ad 𝕜 K (iW C)).comp iN) = 0) ∧
      (∀ X, (iN X : Mat) = Matrix.fromBlocks X.1.val 0 0 X.2.val) ∧
      (∀ C, (iW C : Mat) = Matrix.fromBlocks 0 (-Cᵀ) C 0) ∧
      (∀ X, (rP X : Mat) =
        Matrix.fromBlocks X.toBlocks₁₁ (X.toBlocks₁₂ + X.toBlocks₂₁ᵀ) 0 X.toBlocks₂₂) := by
  refine ⟨diagonalSkew, offDiagonalSkew, upperPart, lowerPart,
    compactDiagonalPart, compactLowerPart, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro X
    ext i j
    cases i <;> cases j <;>
      simp [upperPart, offDiagonalSkew, lowerPart] <;> ring
  · apply LinearMap.ext
    intro X
    apply Subtype.ext
    ext i j
    have hh := congrArg (fun M : Mat ↦ M i j)
      ((LieAlgebra.Orthogonal.mem_so _ _ _).mp X.property)
    change X.val j i = -X.val i j at hh
    cases i <;> cases j <;>
      simp [diagonalSkew, compactDiagonalPart, offDiagonalSkew, compactLowerPart, lowerPart]
    exact neg_eq_iff_eq_neg.mpr hh
  · apply LinearMap.ext
    intro X
    apply Subtype.ext
    have hz (d : D) (a : A) : X.val (.inr d) (.inl a) = 0 :=
      X.property (by simp [blockWeight])
    ext i j
    cases i <;> cases j <;> simp [upperPart, hz]
  · intro C
    apply LinearMap.ext
    intro X
    apply Prod.ext <;> apply Subtype.ext <;> ext i j <;>
      simp [compactDiagonalPart, offDiagonalSkew, diagonalSkew, LieAlgebra.ad_apply,
        Ring.lie_def, Matrix.fromBlocks_multiply]
  · intro X
    rfl
  · intro C
    rfl
  · intro X
    rfl

end ClassicalFPP.MatrixNormalization
