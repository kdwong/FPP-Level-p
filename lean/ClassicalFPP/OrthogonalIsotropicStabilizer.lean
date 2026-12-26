import ClassicalFPP.OrthogonalIsotropicGraph

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Matrix

namespace ClassicalFPP.OrthogonalIsotropicGraph

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

local notation "SO[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type _)
local notation "E[" I "," K "]" => (I ⊕ (I ⊕ K) → ℝ)

theorem compactAction_diagonalEmbedding (g : SO[T] × SO[T ⊕ J]) (u : T → ℝ) :
    compactAction g (diagonalEmbedding u) =
      Sum.elim (g.1.val *ᵥ u)
        (Sum.elim (g.2.val.toBlocks₁₁ *ᵥ u) (g.2.val.toBlocks₂₁ *ᵥ u)) := by
  have hB : g.2.val = Matrix.fromBlocks g.2.val.toBlocks₁₁ g.2.val.toBlocks₁₂
      g.2.val.toBlocks₂₁ g.2.val.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks _).symm
  have h₁ : g.2.val.toBlocks₁₂ *ᵥ (fun _ : J ↦ (0 : ℝ)) = 0 :=
    Matrix.mulVec_zero _
  have h₂ : g.2.val.toBlocks₂₂ *ᵥ (fun _ : J ↦ (0 : ℝ)) = 0 :=
    Matrix.mulVec_zero _
  change (Matrix.fromBlocks g.1.val 0 0 g.2.val) *ᵥ
    Sum.elim u (Sum.elim u 0) = _
  conv_lhs => rw [hB]
  simp [Matrix.fromBlocks_mulVec, Function.comp_def, h₁, h₂]

theorem preserves_isotropicGraph_iff_block_columns (g : SO[T] × SO[T ⊕ J]) :
    (∀ x : E[T,J], x ∈ isotropicGraph → compactAction g x ∈ isotropicGraph) ↔
      g.2.val.toBlocks₁₁ = g.1.val ∧ g.2.val.toBlocks₂₁ = 0 := by
  constructor
  · intro h
    have hu (u : T → ℝ) := (mem_isotropicGraph_iff _).mp
      (h (diagonalEmbedding u) ⟨u, rfl⟩)
    constructor
    · ext a b
      have h := (hu (Pi.single b 1)).1 a
      simpa [compactAction_diagonalEmbedding, Matrix.mulVec, dotProduct,
        Pi.single_apply] using h
    · ext a b
      have h := (hu (Pi.single b 1)).2 a
      simpa [compactAction_diagonalEmbedding, Matrix.mulVec, dotProduct,
        Pi.single_apply] using h
  · rintro ⟨h₁, h₂⟩ x ⟨u, rfl⟩
    rw [compactAction_diagonalEmbedding, h₁, h₂]
    exact (mem_isotropicGraph_iff _).mpr ⟨fun _ ↦ rfl, by simp⟩

theorem orthogonal_upper_block_eq_zero (A : SO[T]) (B : SO[T ⊕ J])
    (h₁ : B.val.toBlocks₁₁ = A.val) (h₂ : B.val.toBlocks₂₁ = 0) :
    B.val.toBlocks₁₂ = 0 := by
  have hA := (Matrix.mem_orthogonalGroup_iff T ℝ).mp A.property.1
  have hB := (Matrix.mem_orthogonalGroup_iff' (T ⊕ J) ℝ).mp B.property.1
  rw [← Matrix.fromBlocks_toBlocks B.val, h₁, h₂,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at hB
  rw [← Matrix.fromBlocks_one] at hB
  have h := congrArg Matrix.toBlocks₁₂ hB
  have h' : A.valᵀ * B.val.toBlocks₁₂ = 0 := by
    simpa only [Matrix.toBlocks_fromBlocks₁₂, Matrix.transpose_zero, Matrix.zero_mul,
      zero_add, add_zero] using h
  calc
    B.val.toBlocks₁₂ = (A.val * A.valᵀ) * B.val.toBlocks₁₂ := by rw [hA, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, h', Matrix.mul_zero]

theorem residual_specialOrthogonal (A : SO[T]) (B : SO[T ⊕ J])
    (h₁ : B.val.toBlocks₁₁ = A.val) (h₂ : B.val.toBlocks₂₁ = 0) :
    B.val.toBlocks₂₂ ∈ Matrix.specialOrthogonalGroup J ℝ := by
  have h₃ := orthogonal_upper_block_eq_zero A B h₁ h₂
  have hB := (Matrix.mem_orthogonalGroup_iff (T ⊕ J) ℝ).mp B.property.1
  have hd := (Matrix.mem_specialOrthogonalGroup_iff.mp B.property).2
  rw [← Matrix.fromBlocks_toBlocks B.val, h₁, h₂, h₃,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at hB
  apply Matrix.mem_specialOrthogonalGroup_iff.mpr
  constructor
  · apply (Matrix.mem_orthogonalGroup_iff J ℝ).mpr
    rw [← Matrix.fromBlocks_one] at hB
    simpa only [Matrix.toBlocks_fromBlocks₂₂, Matrix.transpose_zero, Matrix.zero_mul,
      zero_add] using congrArg Matrix.toBlocks₂₂ hB
  · rw [← Matrix.fromBlocks_toBlocks B.val, h₁, h₂, h₃,
      Matrix.det_fromBlocks_zero₂₁,
      (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2, one_mul] at hd
    exact hd

/-- The full compact stabilizer retains the entire residual special orthogonal factor. -/
theorem mem_range_compactInclusion_iff (g : SO[T] × SO[T ⊕ J]) :
    g ∈ (compactInclusion (T := T) (J := J)).range ↔
      ∀ x : E[T,J], x ∈ isotropicGraph → compactAction g x ∈ isotropicGraph := by
  constructor
  · rintro ⟨h, rfl⟩
    exact compactInclusion_preserves_isotropicGraph h
  · intro h
    obtain ⟨h₁, h₂⟩ := (preserves_isotropicGraph_iff_block_columns g).mp h
    let R : SO[J] := ⟨g.2.val.toBlocks₂₂, residual_specialOrthogonal g.1 g.2 h₁ h₂⟩
    refine ⟨(g.1, R), ?_⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change Matrix.fromBlocks g.1.val 0 0 g.2.val.toBlocks₂₂ = g.2.val
      rw [← h₁, ← orthogonal_upper_block_eq_zero g.1 g.2 h₁ h₂, ← h₂]
      exact Matrix.fromBlocks_toBlocks _

end ClassicalFPP.OrthogonalIsotropicGraph
