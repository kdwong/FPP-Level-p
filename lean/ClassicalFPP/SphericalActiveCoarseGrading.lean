import ClassicalFPP.SphericalActiveDiagonalBlocks
import ClassicalFPP.SphericalActiveParabolic

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


def merged (i : Fin n) (j : I) : ℕ := if j = i.succ then i.val else j.val

theorem merged_le (i : Fin n) (j k : I) :
    merged i j ≤ merged i k ↔ permissible i j k := by
  have h₁ : i.castSucc.val = i.val := rfl
  have h₂ : i.succ.val = i.val + 1 := rfl
  unfold merged permissible
  split_ifs <;> omega

/-- The diagonal grading having precisely the two adjacent heights equal. -/
def coarse (T : Type) [DecidableEq T] (i : Fin n) :
    Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ :=
  Matrix.diagonal (fun a ↦ (merged i a.1 : ℂ))

theorem coarse_axis_sum (i : Fin n) :
    coarse T i = ∑ j : I, (merged i j : ℂ) • axis T j := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases hab : a = b
  · subst b
    simp [coarse,axis,smul_eq_mul]
  · simp [coarse,axis,Matrix.diagonal_apply,hab]

theorem coarse_fixed (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) (i : Fin n)
    (hp : e (pairAxis T i) = pairAxis T i)
    (h : ∀ j, j ≠ i.castSucc → j ≠ i.succ → e (axis T j) = axis T j) :
    e (coarse T i) = coarse T i := by
  have hn : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have h₀ : i.castSucc ∈ (Finset.univ : Finset (Fin (n+1))) := Finset.mem_univ _
  have h₁ : i.succ ∈ Finset.univ.erase i.castSucc := Finset.mem_erase.mpr ⟨hn.symm,Finset.mem_univ _⟩
  rw [coarse_axis_sum,← Finset.add_sum_erase _ _ h₀,← Finset.add_sum_erase _ _ h₁,
    ← add_assoc,show merged i i.castSucc = merged i i.succ by simp [merged,hn],
    ← smul_add,← show pairAxis T i = axis T i.castSucc + axis T i.succ from rfl,map_add,map_smul,hp,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj₁ := Finset.mem_erase.mp hj
  rw [map_smul,h _ (Finset.mem_erase.mp hj₁.2).1 hj₁.1]

theorem coarse_bracket (i : Fin n) (X : Full) (a b : J) :
    ⁅coarse T i,X⁆ a b =
      ((merged i a.1 : ℂ) - (merged i b.1 : ℂ)) * X a b := by
  rw [Ring.lie_def,coarse,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem coarse_single (i : Fin n) (a b : J) (z : ℂ) :
    ⁅coarse T i,Matrix.single a b z⁆ =
      ((merged i a.1 : ℂ) - (merged i b.1 : ℂ)) • Matrix.single a b z := by
  ext c d
  rw [coarse_bracket,Matrix.smul_apply,smul_eq_mul]
  by_cases ha : a = c
  · subst c
    by_cases hb : b = d
    · subst d; rfl
    · simp [Matrix.single_apply,hb]
  · simp [Matrix.single_apply,ha]

end ClassicalFPP.SectionNine.ActiveBlock
