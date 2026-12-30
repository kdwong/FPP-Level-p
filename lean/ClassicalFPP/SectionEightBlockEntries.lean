import ClassicalFPP.SectionEightPositiveChains
import AlgebraicFPP.UnitaryBlockSpectrum

/-! Both directions of the comparison between individual exponents and the signed spectrum. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
namespace ClassicalFPP.SectionEight
open SectionSix
variable {I : Type} [Fintype I] {S : Sites I} {p q : ℕ}
  {B : UnitaryBlockDatum p q} {s : ℝ} {d : ℕ} {t : ℤ} {w v : I → ℝ}

/-- Counting the multiplicity of a single difference proves that every
entry of a block occurs at its own content in the original row. -/
theorem block_entry {c : I → ℝ} {b : UnitaryBlock}
    (h : BlockSpectrum c w b s) (x : ℝ) (hx : Belongs b x) :
    ∃ i, c i = b.content - s ∧ w i = x - s := by
  let f (z : ℝ) : ℕ := if z = x - b.content then 1 else 0
  have he := h f
  by_contra hn
  have hz : (∑ i, if c i = b.content - s then f (w i - c i) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i hi
      exact if_neg (fun e ↦ hn ⟨i,hi,by linarith⟩)
    rfl
  rw [hz] at he
  rcases hx with ⟨k,hk⟩|⟨hne,hx⟩
  · have hpos : 0 < ∑ i, (f (b.exponent i) + f (-b.exponent i)) := by
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨k,Finset.mem_univ _,?_⟩
      rcases hk with hk|hk
      · have eq : b.exponent k = x - b.content := by linarith
        exact Nat.add_pos_left (by simp [f,eq]) _
      have eq : -b.exponent k = x - b.content := by linarith
      have hone : f (-b.exponent k) = 1 := if_pos eq
      omega
    exact (Nat.ne_of_gt (Nat.add_pos_left hpos _)) he.symm
  rw [if_neg hne,show f 0 = 1 by simp [f,hx]] at he
  omega

theorem block_placement
    (hv : ∀ i, |v i| = |w i| ∧ (0 < Longest.height S d i → v i = w i))
    (hs : ∀ k, BlockSpectrum S.content w (B.block k) s) (k : Fin B.length)
    (x : ℝ) (hx : Belongs (B.block k) x) :
    ∃ i, S.content i = (B.block k).content - s ∧ |v i| = |x - s| ∧
      (0 < Longest.height S d i → v i = x - s) := by
  obtain ⟨i,hi,he⟩ := block_entry (hs k) x hx
  exact ⟨i,hi,(hv i).1.trans (congrArg abs he),fun h ↦ ((hv i).2 h).trans he⟩

end ClassicalFPP.SectionEight
