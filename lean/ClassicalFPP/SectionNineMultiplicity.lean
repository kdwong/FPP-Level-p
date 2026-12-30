import ClassicalFPP.SectionNineShortRoots
import ClassicalFPP.SectionNineLists

/-! The blocks of a dominant row and the orders of the spherical factors. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open Rows
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}


def multiplicity (μ : Fin n → ℕ) (k : ℕ) :=
  (Finset.univ.filter fun i ↦ μ i = k).card

theorem endpoints (hm : Antitone μ) {k : ℕ} (hk : 2 ≤ multiplicity μ k) :
    ∃ i j, i < j ∧ μ i = k ∧ μ j = k ∧ (∀ a, a < i → k < μ a) ∧ ∀ a, j < a → μ a < k := by
  let s := Finset.univ.filter fun i ↦ μ i = k
  have ht : 1 < s.card := hk
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp ht
  have hs : s.Nonempty := ⟨x,hx⟩
  let i := s.min' hs
  let j := s.max' hs
  have hi : μ i = k := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hj : μ j = k := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hle (a) (ha : a ∈ s) : i ≤ a ∧ a ≤ j := ⟨s.min'_le a ha, s.le_max' a ha⟩
  refine ⟨i,j,?_,hi,hj,?_,?_⟩
  · have := hle _ hx
    have := hle _ hy
    omega
  · intro a ha
    exact lt_of_le_of_ne (hi ▸ hm ha.le) fun he ↦
      ha.not_ge (hle a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩)).1
  intro a ha
  exact lt_of_le_of_ne (hj ▸ hm ha.le) fun he ↦
    ha.not_ge (hle a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)).2

theorem block_of_two (hm : Antitone μ) {k : ℕ} (hp : 0 < k) (hk : 2 ≤ multiplicity μ k) :
    ∃ i j, Block μ i j ∧ μ j = k := by
  obtain ⟨a,b,hab,ha,hb,h₁,h₂⟩ := endpoints hm hk
  exact ⟨a,b,⟨hm,hab,ha.trans hb.symm,hb.symm ▸ hp,ha.symm ▸ h₁,hb.symm ▸ h₂⟩,hb⟩

theorem residual_of_two (hm : Antitone μ) (hk : 2 ≤ multiplicity μ 0) :
    ∃ i j, Residual μ i j := by
  obtain ⟨a,b,hab,ha,_,h₁,_⟩ := endpoints hm hk
  exact ⟨a,⟨a.val+1,by omega⟩,hm,rfl,h₁,ha⟩

/-- Angular character and order prescribed by a lowest symplectic row. -/
def HasOrder (μ : Fin n → ℕ) (F : Factor) : Prop :=
  (∃ k : ℕ, 0 < k ∧ F.kind = .complex ((k : ℝ)+1) ∧ multiplicity μ k = F.n+1) ∨
    (F.kind = .quaternionic ∧ multiplicity μ 0 = F.n+1)

inductive Change (μ : Fin n → ℕ) (F : Factor) : (Fin n → ℕ) → Prop
  | complex {i j : Fin n} (h : Block μ i j) (hk : F.kind = .complex ((μ j : ℝ)+1)) :
      Change μ F (move μ i j)
  | residual {i j : Fin n} (h : Residual μ i j) (hk : F.kind = .quaternionic) :
      Change μ F (insertTwo μ i j)

theorem HasOrder.change {F : Factor} (h : HasOrder μ F) (hm : Antitone μ) (hn : 0 < F.n) :
    ∃ τ, Change μ F τ := by
  rcases h with ⟨k,hk,he,hd⟩|⟨he,hd⟩
  · obtain ⟨i,j,hij,hj⟩ := block_of_two hm hk (by omega)
    exact ⟨_,.complex hij (by rw [hj,he])⟩
  obtain ⟨i,j,hij⟩ := residual_of_two hm (by omega)
  exact ⟨_,.residual hij he⟩

end TypeC
end ClassicalFPP.SectionNine
