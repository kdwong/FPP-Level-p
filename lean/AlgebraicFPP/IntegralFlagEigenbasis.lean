import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixRealAxes

/-! From a real orthogonal frame to a basis of compact weight vectors. -/
noncomputable section
open Module Complex
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000
namespace ClassicalFPP.SectionSix.VectorIndex

variable {V : Type} [AddCommGroup V] [Module ℂ V] {s δ : ℕ}
    (b : Basis (VectorIndex s δ) ℂ V)

def eigenvectors : VectorIndex s δ → V
  | .inl i => polar b i false
  | .inr (.inl i) => polar b i true
  | .inr (.inr i) => b (.inr (.inr i))

theorem eigenvectors_span : ⊤ ≤ Submodule.span ℂ (Set.range (eigenvectors b)) := by
  let W := Submodule.span ℂ (Set.range (eigenvectors b))
  have hs (i) : eigenvectors b i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  have hp (i : Fin s) : b (.inl i) + I • b (.inr (.inl i)) ∈ W := hs (.inl i)
  have hm (i : Fin s) : b (.inl i) - I • b (.inr (.inl i)) ∈ W := by
    simpa [eigenvectors,polar,reflectVector,sub_eq_add_neg] using hs (.inr (.inl i))
  rw [← b.span_eq,Submodule.span_le]
  rintro _ ⟨i|i|z,rfl⟩
  · apply (W.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp
    rw [two_smul, show b (.inl i) + b (.inl i) =
        (b (.inl i) + I • b (.inr (.inl i))) + (b (.inl i) - I • b (.inr (.inl i))) by abel]
    exact W.add_mem (hp _) (hm _)
  · apply (W.smul_mem_iff I_ne_zero).mp
    apply (W.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp
    rw [two_smul, show I • b (.inr (.inl i)) + I • b (.inr (.inl i)) =
        (b (.inl i) + I • b (.inr (.inl i))) - (b (.inl i) - I • b (.inr (.inl i))) by abel]
    exact W.sub_mem (hp _) (hm _)
  exact hs (.inr (.inr z))

def eigenBasis : Basis (VectorIndex s δ) ℂ V :=
  basisOfTopLeSpanOfCardEqFinrank _ (eigenvectors_span b) (finrank_eq_card_basis b).symm

@[simp] theorem eigenBasis_apply (j : VectorIndex s δ) :
    eigenBasis b j = eigenvectors b j :=
  congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ (eigenvectors_span b) _) j

theorem eigenBasis_diagonal (D : V →ₗ[ℂ] V) (x : Fin s → ℂ)
    (hx : ∀ i, D (b (.inl i)) = (I*x i) • b (.inr (.inl i)))
    (hy : ∀ i, D (b (.inr (.inl i))) = (-I*x i) • b (.inl i))
    (hz : ∀ i, D (b (.inr (.inr i))) = 0)
    (j) : D (eigenBasis b j) = orientedValue x δ false j • eigenBasis b j := by
  rcases j with i|i|z <;> simp [eigenvectors,polar,reflectVector,orientedValue,endSign,hx,hy,hz]
  all_goals rw [smul_smul] <;> simp [← mul_assoc] <;> module

#print axioms eigenBasis_diagonal
end ClassicalFPP.SectionSix.VectorIndex
