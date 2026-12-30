import ClassicalFPP.SectionNineComplement

/-! Determination of the orthogonal target from the spherical factor.
The determinant twist is necessary only to change the selected odd
residual character to an even one. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace ClassicalFPP.SectionNine
namespace Rows

open TypeC
variable {n : ℕ} {μ τ : Fin n → ℕ} {F : Factor}

def evenCount (μ : Fin n → ℕ) := n - (column μ 1 + column μ 2)
def oddCount (μ : Fin n → ℕ) := column μ 1 - column μ 2

theorem complement_even (h : Admissible n μ) : evenCount (complement μ) = oddCount μ := by
  unfold evenCount oddCount
  rw [h.complement_column,Admissible.complement_two]
  have := h.2
  omega

theorem complement_odd (h : Admissible n μ) : oddCount (complement μ) = evenCount μ := by
  rw [← complement_even h.complemented,h.complement_twice]

theorem self_complement (h : Admissible n μ) :
    complement μ = μ ↔ evenCount μ = oddCount μ := by
  constructor
  · intro he
    exact (congrArg evenCount he.symm).trans (complement_even h)
  intro he
  unfold evenCount oddCount at he
  have hc := two_le_one μ
  have := h.2
  funext i
  have := below_column h.1 1 i
  unfold complement
  split_ifs <;> omega

inductive RealOrder (μ : Fin n → ℕ) (F : Factor) (odd : Bool) : Prop
  | complex (k : ℕ) (hk : 2 ≤ k) (hF : F.kind = .complex ((k : ℝ)-1))
      (hs : TypeC.multiplicity μ k = F.n+1) : RealOrder μ F odd
  | residual (hF : F.kind = .real)
      (hs : (if odd then oddCount μ else evenCount μ) = F.n+1) : RealOrder μ F odd

inductive RealChange (μ : Fin n → ℕ) (F : Factor) (odd : Bool) : (Fin n → ℕ) → Prop
  | complex {i j : Fin n} (h : Block μ i j) (hk : 2 ≤ μ j)
      (hF : F.kind = .complex ((μ j : ℝ)-1)) : RealChange μ F odd (move μ i j)
  | even {i j : Fin n} (he : odd = false) (h : RealBlock n μ i j)
      (hF : F.kind = .real) : RealChange μ F odd (insertTwo μ i j)
  | oddParity {i j : Fin n} (he : odd = true) (h : RealBlock n (complement μ) i j)
      (hF : F.kind = .real) :
      RealChange μ F odd (complement (insertTwo (complement μ) i j))

theorem RealOrder.change {b : Bool} (h : RealOrder μ F b)
    (hm : Admissible n μ) (hn : 0 < F.n) : ∃ τ, RealChange μ F b τ := by
  cases h with
  | complex k hk hF hs =>
    obtain ⟨i,j,hij,hj⟩ := block_of_two hm.1 (show 0 < k by omega) (by omega)
    exact ⟨_,.complex hij (hj.symm ▸ hk) (by rw [hj,hF])⟩
  | residual hF hs =>
    cases b with
    | false =>
      have ht : evenCount μ = F.n + 1 := hs
      obtain ⟨i,j,hij⟩ := hm.exists_real_block (show 2 ≤ evenCount μ by omega)
      exact ⟨_,.even rfl hij hF⟩
    | true =>
      have ht : oddCount μ = F.n + 1 := hs
      obtain ⟨i,j,hij⟩ := hm.complemented.exists_real_block
        (show 2 ≤ evenCount (complement μ) by rw [complement_even hm]; omega)
      exact ⟨_,.oddParity rfl hij hF⟩

theorem RealChange.pieri {b : Bool} (h : RealChange μ F b τ) (hm : Admissible n μ) :
    (∃ ξ, TwoBoxes n μ τ ξ) ∨
      ∃ ρ ξ, τ = complement ρ ∧ TwoBoxes n (complement μ) ρ ξ := by
  cases h with
  | complex h hk _ => exact Or.inl ⟨_,h.orthogonal hm hk⟩
  | even _ h _ => exact Or.inl ⟨_,h.orthogonal⟩
  | oddParity _ h _ => exact Or.inr ⟨_,_,rfl,h.orthogonal⟩

end Rows
end ClassicalFPP.SectionNine
