import ClassicalFPP.SectionEightAreaEvaluation

/-! Simplicity of the space of alternating matrices under the infinitesimal exterior-square action. -/
noncomputable section
open Matrix
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2700

variable {ι : Type} [Fintype ι]

/-- The infinitesimal action of an endomorphism on an alternating tensor. -/
def exteriorDerivative (A : Matrix ι ι ℂ) (B : alternating ι) : alternating ι :=
  ⟨A * B.val + B.val * Aᵀ,by
    change (A * B.val + B.val * Aᵀ)ᵀ = -(A * B.val + B.val * Aᵀ)
    rw [transpose_add,transpose_mul,transpose_mul,transpose_transpose,
      show B.valᵀ = -B.val from B.property,Matrix.neg_mul,Matrix.mul_neg,neg_add,add_comm]⟩

theorem exteriorDerivative_product (A C : Matrix ι ι ℂ) (B : alternating ι) :
    (exteriorDerivative A (exteriorDerivative C B) - exteriorDerivative (A*C) B).val =
      A * B.val * Cᵀ + C * B.val * Aᵀ := by
  change A * (C * B.val + B.val * Cᵀ) + (C * B.val + B.val * Cᵀ) * Aᵀ -
    (A*C * B.val + B.val * (A*C)ᵀ) = _
  simp only [Matrix.mul_add,Matrix.add_mul,transpose_mul,Matrix.mul_assoc]
  abel

variable [DecidableEq ι]

theorem exteriorDerivative_single (B : alternating ι) (i j k l : ι) :
    exteriorDerivative (single i k 1) (exteriorDerivative (single j l 1) B) -
      exteriorDerivative (single i k 1 * single j l 1) B =
      B.val k l • basic i j := by
  have h : B.val l k = -B.val k l :=
    congrFun (congrFun (show B.valᵀ = -B.val from B.property) k) l
  apply Subtype.ext
  rw [exteriorDerivative_product,transpose_single,transpose_single,single_mul_mul_single,
    single_mul_mul_single,h]
  change _ = B.val k l • (single i j (1:ℂ) - single j i (1:ℂ))
  rw [smul_sub,Matrix.smul_single,Matrix.smul_single]
  simp [sub_eq_add_neg,Matrix.single_neg]

/-- Acting twice with elementary matrices on any nonzero tensor
produces all coordinate wedges. -/
theorem alternating_simple (S : Submodule ℂ (alternating ι))
    (hS : ∀ A B, B ∈ S → exteriorDerivative A B ∈ S)
    (B : alternating ι) (hB : B ∈ S) (hn : B ≠ 0) : S = ⊤ := by
  obtain ⟨k,l,h⟩ : ∃ k l, B.val k l ≠ 0 := by
    by_contra! hz
    exact hn (Subtype.ext (Matrix.ext fun i j ↦ hz i j))
  have hm (i j : ι) : basic i j ∈ S := by
    apply (S.smul_mem_iff h).mp
    rw [← exteriorDerivative_single]
    exact S.sub_mem (hS _ _ (hS _ _ hB)) (hS _ _ hB)
  by_contra ht
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr ht)
  exact hf (ext_basic fun i j ↦ hk (hm i j))

end ClassicalFPP.SectionEight.Areas
