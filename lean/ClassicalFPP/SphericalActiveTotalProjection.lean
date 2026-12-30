import ClassicalFPP.SphericalActiveSpectators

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


theorem axis_sum :
    (1 : Full) = ∑ j : I, axis T j := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst b
    simp [axis]
  · simp [axis,Matrix.diagonal_apply,Matrix.one_apply,h]

/-- The sum of the fixed projections is the identity. -/
theorem one_fixed (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) (i : Fin n)
    (hp : e (pairAxis T i) = pairAxis T i)
    (h : ∀ j, j ≠ i.castSucc → j ≠ i.succ → e (axis T j) = axis T j) :
    e 1 = 1 := by
  have hn : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have h₀ : i.castSucc ∈ (Finset.univ : Finset (Fin (n+1))) := Finset.mem_univ _
  have h₁ : i.succ ∈ Finset.univ.erase i.castSucc := Finset.mem_erase.mpr ⟨hn.symm,Finset.mem_univ _⟩
  rw [axis_sum, ← Finset.add_sum_erase _ _ h₀, ← Finset.add_sum_erase _ _ h₁,
    ← add_assoc, ← show pairAxis T i = axis T i.castSucc + axis T i.succ from rfl,
    map_add,hp,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj₁ := Finset.mem_erase.mp hj
  exact h _ (Finset.mem_erase.mp hj₁.2).1 hj₁.1

/-- The matrix of a map between a specified pair of direct summands. -/
def entry (X : Full) (j k : I) : Small :=
  X.submatrix (Prod.mk j) (Prod.mk k)

theorem entry_scalar {X : Full} {j : I} {z : ℂ}
    (he : entry X j j = z • (1 : Small)) :
    ∃ c : ℂ, ∀ t u, X (j,t) (j,u) = c * if t = u then 1 else 0 := by
  refine ⟨z, fun t u ↦ ?_⟩
  change entry X j j t u = _
  rw [he, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]

end ClassicalFPP.SectionNine.ActiveBlock
