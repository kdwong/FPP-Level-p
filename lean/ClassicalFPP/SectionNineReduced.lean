import ClassicalFPP.SectionNineDescents

/-! Independence of a product of exchange operators from the reduced word. -/
noncomputable section
namespace ClassicalFPP.SectionNine.Descent
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {n : ℕ} {X : Type*}
local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

/-- An exchange depends on the ordering before it and on the two positions
being interchanged. Only descents are used. -/
structure Relations (n : ℕ) (X : Type*) where
  first : X
  step : Equiv.Perm (Fin (n+1)) → Fin n → X → X
  commute (σ : Equiv.Perm (Fin (n+1))) (i j : Fin n) (h : i.succ < j.castSucc)
      (hi : Falls σ i) (hj : Falls σ j) (v : X) :
    step σ i (step (exchange σ i) j v) = step σ j (step (exchange σ j) i v)
  braid (σ : Equiv.Perm (Fin (n+1))) (i j : Fin n) (h : i.succ = j.castSucc)
      (hi : Falls σ i) (hj : Falls σ j) (v : X) :
    step σ i (step (exchange σ i) j (step (exchange (exchange σ i) j) i v)) =
    step σ j (step (exchange σ j) i (step (exchange (exchange σ j) i) j v))

namespace Relations
variable (R : Relations n X)

/-- A product along a reduced expression, starting from the identity. -/
inductive Value : S → X → Prop where
  | first : Value (Equiv.refl _) R.first
  | step {σ : S} (i : Fin n) (hi : Falls σ i) {v : X} (hv : Value (exchange σ i) v) :
      Value σ (R.step σ i v)

theorem exists_value : ∀ σ : S, ∃ v, R.Value σ v := by
  apply permutation_induction
  · exact ⟨_,.first⟩
  rintro σ i hi ⟨v,hv⟩
  exact ⟨_,.step i hi hv⟩

private def UniqueAt (σ : S) := ∀ x y, R.Value σ x → R.Value σ y → x = y

private theorem ordered {σ : S} (hu : ∀ ρ : S, order ρ < order σ → R.UniqueAt ρ)
    {i j : Fin n} (hi : Falls σ i) (hj : Falls σ j) (h : i < j)
    {x y : X} (hx : R.Value (exchange σ i) x) (hy : R.Value (exchange σ j) y) :
    R.step σ i x = R.step σ j y := by
  have ui := hu _ (decreases hi)
  have uj := hu _ (decreases hj)
  by_cases he : i.succ = j.castSucc
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := overlap_descents he hi hj
    have e : exchange (exchange (exchange σ i) j) i = exchange (exchange (exchange σ j) i) j :=
      Equiv.ext fun k ↦ congrArg σ (overlapping_braid he k)
    obtain ⟨z,hz⟩ := R.exists_value (exchange (exchange (exchange σ i) j) i)
    have ex := ui x _ hx (.step j h₁ (.step i h₂ hz))
    rw [e] at hz
    have ey := uj y _ hy (.step i h₃ (.step j h₄ hz))
    rw [ex,ey]
    exact R.braid σ i j he hi hj z
  have hf : i.succ < j.castSucc := lt_of_le_of_ne (show i.val + 1 ≤ j.val from h) he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := disjoint hf
  have ha : Falls (exchange σ i) j := by
    simpa only [Falls,exchange,Equiv.trans_apply,h₁,h₂] using hj
  have hb : Falls (exchange σ j) i := by
    simpa only [Falls,exchange,Equiv.trans_apply,h₃,h₄] using hi
  have e : exchange (exchange σ i) j = exchange (exchange σ j) i :=
    Equiv.ext fun k ↦ congrArg σ (disjoint_commute hf k)
  obtain ⟨z,hz⟩ := R.exists_value (exchange (exchange σ i) j)
  have ex := ui x _ hx (.step j ha hz)
  rw [e] at hz
  have ey := uj y _ hy (.step i hb hz)
  rw [ex,ey]
  exact R.commute σ i j hf hi hj z

private theorem unique_of_smaller (σ : S) (h : ∀ ρ : S, order ρ < order σ → R.UniqueAt ρ) :
    R.UniqueAt σ := by
  intro x y hx hy
  cases hx with
  | first =>
    cases hy with
    | first => rfl
    | step j hj => exact False.elim ((show j.castSucc < j.succ from Fin.castSucc_lt_succ).not_gt hj)
  | step i hi hx =>
    cases hy with
    | first => exact False.elim ((show i.castSucc < i.succ from Fin.castSucc_lt_succ).not_gt hi)
    | step j hj hy =>
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact R.ordered h hi hj hij hx hy
      · exact congrArg _ (h _ (decreases hi) _ _ hx hy)
      · exact (R.ordered h hj hi hij hy hx).symm

/-- All reduced expressions for the same permutation give the same value.
The proof uses the least counterexample for the lexicographic order. -/
theorem unique {σ : S} {x y : X} (hx : R.Value σ x) (hy : R.Value σ y) : x = y := by
  classical
  by_contra h
  let bad := Finset.univ.filter fun π : S ↦ ¬ R.UniqueAt π
  have hn : bad.Nonempty :=
    ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hu ↦ h (hu x y hx hy)⟩⟩
  obtain ⟨π,hπ,hm⟩ := Finset.exists_min_image bad order hn
  apply (Finset.mem_filter.mp hπ).2
  apply R.unique_of_smaller
  intro ρ hr
  by_contra hρ
  exact (hm ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hρ⟩)).not_gt hr

def product (σ : S) := Classical.choose (R.exists_value σ)

theorem value (σ : S) : R.Value σ (R.product σ) := Classical.choose_spec (R.exists_value σ)

theorem product_one : R.product (Equiv.refl _) = R.first := R.unique (R.value _) .first

theorem product_exchange (σ : S) (i : Fin n) (hi : Falls σ i) :
    R.product σ = R.step σ i (R.product (exchange σ i)) :=
  R.unique (R.value σ) (.step i hi (R.value _))

end Relations
end ClassicalFPP.SectionNine.Descent
