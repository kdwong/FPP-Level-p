import ClassicalFPP.SectionNineResidualColumns

/-! The two orthogonal changes after restriction to the identity component. -/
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


namespace Residual
variable (h : RealBlock N μ i j)
include h

theorem alternatives (hN : N = n+n+odd.toNat) :
    length (insertTwo μ i j) = length μ + 1 ∨
    (length (insertTwo μ i j) = length μ ∧ odd = true ∧ length μ = n ∧ i.val < n) ∨
    (length (insertTwo μ i j) + 1 = length μ ∧ i.val < length (insertTwo μ i j)) := by
  have hi := (height h).2
  rw [next_length h]
  unfold length
  cases odd <;> simp at hN ⊢ <;> omega

theorem restricted (hN : N = n+n+odd.toNat) (hn : n ≤ N) :
    ∃ v, Shift odd (restrictRow hn μ) v ∧
      row (restrictRow hn (insertTwo μ i j)) = row (restrictRow hn μ) + v := by
  have hb := (height h).1
  have hm := rank_bound hN μ
  have ht := rank_bound hN (insertTwo μ i j)
  have hu := alternatives h hN
  let a : Fin n := ⟨i.val,by omega⟩
  have ha : a.val = i.val := rfl
  have hf := first h hn ha
  have hp := restrict_positive hn h.order
  rcases hu with he | ⟨he, ho, hl, _⟩ | ⟨he, hi⟩
  · let b : Fin n := ⟨length μ,by omega⟩
    have hbl : b.val = length μ := rfl
    have hz : restrictRow hn μ b = 0 := by have := hp b; omega
    have hg : Starts (restrictRow hn μ) b := by
      intro k hk
      rw [hz]
      exact (hp k).mpr hk
    have hd (e : a = b) (k : Fin n) (hk : k < a) :
        restrictRow hn μ a + 2 ≤ restrictRow hn μ k := by
      have := before_first h hn ha k hk
      rw [e,hz,zero_add]
      exact this
    refine ⟨_,.sum a b hb hf hg hd,?_⟩
    funext k
    rw [change h hn a ha,he,Pi.add_apply,Pi.add_apply,axis_apply b]
    simp only [Fin.ext_iff,hbl]
    split_ifs <;> first | omega | ring
  · refine ⟨_,.single a ho hf (fun k ↦ (hp k).mpr (by omega)),?_⟩
    funext k
    rw [change h hn a ha,he,Pi.add_apply]
    ring
  · let b : Fin n := ⟨length (insertTwo μ i j),by omega⟩
    have hbl : b.val = length (insertTwo μ i j) := rfl
    have hb₀ : 0 < restrictRow hn μ b := (hp b).mpr (by omega)
    have hg : Ends (restrictRow hn μ) b := by
      intro k hk
      have := hp k
      omega
    refine ⟨_,.diff a b hi hf hg hb₀,?_⟩
    funext k
    rw [change h hn a ha,Pi.add_apply,Pi.sub_apply,axis_apply b]
    simp only [Fin.ext_iff,hbl]
    split_ifs <;> first | omega | ring

end Residual
end TypeBD

open TypeBD
namespace Rows
variable {N n : ℕ} {μ τ : Fin N → ℕ} {odd b : Bool} {F : Factor}

theorem RealChange.restricted (h : RealChange μ F b τ) (hN : N = n+n+odd.toNat)
    (hn : n ≤ N) (hm : Admissible N μ) :
    ∃ v, Shift odd (restrictRow hn μ) v ∧
      TypeC.row (restrictRow hn τ) = TypeC.row (restrictRow hn μ) + v := by
  cases h with
  | complex h hk _ => exact restrict_move hN hn hm h hk
  | even _ h _ => exact Residual.restricted h hN hn
  | oddParity _ h _ =>
    rw [restrict_complement hn h.orthogonal.target]
    have hh := Residual.restricted h hN hn
    rwa [restrict_complement hn hm] at hh

end Rows
end ClassicalFPP.SectionNine
