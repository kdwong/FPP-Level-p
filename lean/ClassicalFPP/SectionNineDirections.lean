import ClassicalFPP.SectionNineShortRoots

/-! Sufficient inequalities on rows for a traceless symmetric-square
neighbor in types B and D. Indices are in the positive orientation. -/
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
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}


def Starts (μ : Fin n → ℕ) (i : Fin n) : Prop := ∀ k, k < i → μ i < μ k

def Ends (μ : Fin n → ℕ) (j : Fin n) : Prop := ∀ k, j < k → μ k < μ j

/-- Row changes on the connected group. The one-coordinate change occurs
only in odd dimension with a full first column. -/
inductive Shift (odd : Bool) (μ : Fin n → ℕ) : (Fin n → ℝ) → Prop
  | diff (i j : Fin n) (hlt : i < j) (hi : Starts μ i) (hj : Ends μ j) (hp : 0 < μ j) :
      Shift odd μ (axis i - axis j)
  | sum (i j : Fin n) (hle : i ≤ j) (hi : Starts μ i) (hj : Starts μ j)
      (hd : i = j → ∀ k, k < i → μ i + 2 ≤ μ k) : Shift odd μ (axis i + axis j)
  | single (i : Fin n) (ho : odd = true) (hi : Starts μ i) (hp : ∀ k, 0 < μ k) :
      Shift odd μ (axis i)

/-- A positive root and its coroot pairing with the original row. -/
inductive Root (odd : Bool) (μ : Fin n → ℕ) : (Fin n → ℝ) → ℕ → Prop
  | diff (p q : Fin n) (h : p < q) : Root odd μ (axis p - axis q) (μ p - μ q)
  | sum (p q : Fin n) (h : p < q) : Root odd μ (axis p + axis q) (μ p + μ q)
  | short (p : Fin n) (ho : odd = true) : Root odd μ (axis p) (2 * μ p)

/-- Cartan test excluding the weight of the forbidden power. -/
def Test (v r : Fin n → ℝ) (m : ℕ) :=
  ∃ x : Fin n → ℝ, (∀ k, x k = 1 ∨ x k = -1) ∧
    2 < v ⬝ᵥ x + ((m : ℝ) + 1) * (r ⬝ᵥ x)

theorem Test.flip (v r : Fin n → ℝ) (m : ℕ) (S : Set (Fin n))
    (h : let x : Fin n → ℝ := fun k ↦ if k ∈ S then -1 else 1
         2 < v ⬝ᵥ x + ((m : ℝ) + 1) * (r ⬝ᵥ x)) : Test v r m := by
  refine ⟨_,?_,h⟩
  intro k
  split <;> simp

theorem Test.ones (v r : Fin n → ℝ) (m : ℕ)
    (h : 2 < v ⬝ᵥ (fun _ ↦ 1) + ((m : ℝ)+1) * (r ⬝ᵥ (fun _ ↦ 1))) : Test v r m :=
  ⟨_,fun _ ↦ Or.inl rfl,h⟩

theorem test_diff (hlt : i < j) (hi : Starts μ i) (hj : Ends μ j) (hp : 0 < μ j)
    (h : Root odd μ r m) : Test (axis i - axis j) r m := by
  cases h with
  | diff p q hpq =>
    by_cases h₁ : p = j ∨ q = i
    · have hm : 0 < ((μ p - μ q : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt (show μ q < μ p by
          rcases h₁ with rfl|rfl
          · exact hj q hpq
          exact hi p hpq)
      apply Test.flip _ _ _ (Set.Ioi p)
      simp only [sub_dotProduct,axis_dot,Set.mem_Ioi,lt_self_iff_false,if_false,if_pos hpq]
      split_ifs <;> first | omega | linarith
    apply Test.flip _ _ _ {j,q}
    push Not at h₁
    simp [sub_dotProduct,hlt.ne,h₁.1,h₁.2.symm,hpq.ne]
    linarith [Nat.cast_nonneg (α := ℝ) (μ p - μ q)]
  | sum p q hpq =>
    by_cases h₁ : p = j ∨ q = j
    · have hm : 0 < ((μ p + μ q : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < μ p + μ q by rcases h₁ with rfl|rfl <;> omega)
      apply Test.ones
      rw [sub_dotProduct,add_dotProduct,axis_dot,axis_dot,axis_dot,axis_dot]
      linarith
    push Not at h₁
    apply Test.flip _ _ _ {j}
    simp [sub_dotProduct,add_dotProduct,hlt.ne,h₁.1,h₁.2]
    linarith [Nat.cast_nonneg (α := ℝ) (μ p),Nat.cast_nonneg (α := ℝ) (μ q)]
  | short p _ =>
    by_cases he : p = j
    · subst p
      apply Test.ones
      simp [sub_dotProduct]
      linarith [show (1 : ℝ) ≤ μ j by exact_mod_cast hp]
    apply Test.flip _ _ _ {j}
    simp [sub_dotProduct,hlt.ne,he]
    linarith [Nat.cast_nonneg (α := ℝ) (μ p)]

end TypeBD
end ClassicalFPP.SectionNine
