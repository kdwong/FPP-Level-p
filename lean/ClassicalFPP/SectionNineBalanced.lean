import ClassicalFPP.SectionNineResidualRestriction

/-! Equal multiplicities of the two parities and the two orientations
of a partition of full length. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {N n : ℕ} {μ τ : Fin N → ℕ} {i j : Fin N} {odd : Bool}


theorem balanced_column (hN : N = n+n) (hm : Admissible N μ)
    (hp : evenCount μ = oddCount μ) : column μ 1 = n := by
  have := hm.2
  have := two_le_one μ
  unfold evenCount oddCount at hp
  omega

theorem residual_shorter (hN : N = n+n) (h : RealBlock N μ i j)
    (hc : column μ 1 = n) : length (insertTwo μ i j) = n - 1 := by
  rw [Residual.next_length h,hc]
  omega

theorem move_size (hn : n ≤ N) (hm : Admissible N μ) (h : Block μ i j) (hk : 2 ≤ μ j)
    (hl : length μ = n) :
    ∑ k, restrictRow hn (move μ i j) k = ∑ k, restrictRow hn μ k := by
  have hj := ((below_column hm.1 2 j).mpr hk).trans_le (two_le_length hm)
  have hi : i.val < length μ := lt_trans h.lt hj
  let a : Fin n := ⟨i.val,by omega⟩
  let b : Fin n := ⟨j.val,by omega⟩
  have hlen : length (move μ i j) = n := by
    rw [← hl,length,length,(h.supports hk).1]
  have he (k : Fin n) :
      restrictRow hn (move μ i j) k + (if k = b then 1 else 0) =
        restrictRow hn μ k + (if k = a then 1 else 0) := by
    have hia : Fin.castLE hn k = i ↔ k = a := by simp [Fin.ext_iff,a]
    have hjb : Fin.castLE hn k = j ↔ k = b := by simp [Fin.ext_iff,b]
    simp only [restrictRow,hlen,hl,if_pos k.isLt,move,hia,hjb]
    have ha : a < b := h.lt
    have hb : μ (Fin.castLE hn b) = μ j := rfl
    split_ifs <;> subst_vars <;> omega
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ ↦ he k
  simpa [Finset.sum_add_distrib] using ht

end TypeBD
namespace Rows
open TypeBD
variable {N m : ℕ} {μ τ : Fin N → ℕ} {b : Bool} {F : Factor}

theorem RealChange.admissible (h : RealChange μ F b τ) (hm : Admissible N μ) :
    Admissible N τ := by
  rcases h.pieri hm with ⟨_,ht⟩|⟨_,_,rfl,ht⟩
  · exact ht.target
  exact ht.target.complemented

/-- A real residual change cannot give a split target. For every
split target the sum of the positive coordinates is preserved. -/
theorem RealChange.split_size (h : RealChange μ F b τ)
    (hN : N = (m+1)+(m+1)) (hn : m+1 ≤ N) (hm : Admissible N μ)
    (hp : evenCount μ = oddCount μ) (ht : 0 < restrictRow hn τ (Fin.last m)) :
    ∑ k, restrictRow hn τ k = ∑ k, restrictRow hn μ k := by
  have hc := balanced_column hN hm hp
  have hl := (restrict_positive hn (h.admissible hm).1 (Fin.last m)).mp ht
  rw [Fin.val_last] at hl
  cases h with
  | complex h hk _ => exact move_size hn hm h hk (by unfold TypeBD.length; omega)
  | even _ h _ =>
    rw [residual_shorter hN h hc] at hl
    omega
  | oddParity _ h _ =>
    rw [restrict_complement hn h.orthogonal.target] at ht
    have he := (restrict_positive hn h.orthogonal.target.1 (Fin.last m)).mp ht
    rw [Fin.val_last,residual_shorter hN h (by rw [hm.complement_column,hc]; omega)] at he
    omega

end Rows
end ClassicalFPP.SectionNine
