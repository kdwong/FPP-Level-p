import ClassicalFPP.SectionNineLists
import Mathlib.Data.Fin.Tuple.Sort

/-! Sorting the exponents belonging to one angular degree in Section 9. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine

/-- If the multiset of real exponents is invariant under negation,
the decreasing enumeration is paired by reversal. Repetitions are allowed. -/
theorem symmetric_of_antitone {n : ℕ} (f : Fin n → ℝ)
    (hf : Antitone f) (ρ : Equiv.Perm (Fin n)) (hρ : ∀ i, f (ρ i) = -f i) :
    ∀ i, f (Fin.rev i) = -f i := by
  have h₁ : Monotone (f ∘ Fin.revPerm) := by
    intro i j h
    exact hf (Fin.rev_le_rev.mpr h)
  have h₂ : Monotone (f ∘ ρ) := by
    intro i j h
    simp only [Function.comp_apply,hρ]
    exact neg_le_neg (hf h)
  intro i
  exact (congrFun (Tuple.unique_monotone h₁ h₂) i).trans (hρ i)

variable {I L : Type} [Fintype I]

/-- The angular label is preserved by a permutation which changes the
signs of the exponents. -/
def SymmetricExponents (a : I → L) (u : I → ℝ) : Prop :=
  ∃ σ : Equiv.Perm I, (∀ i, a (σ i) = a i) ∧ ∀ i, u (σ i) = -u i

variable {a : I → L} {u : I → ℝ}

theorem SymmetricExponents.restrict (h : SymmetricExponents a u) (k : L) :
    ∃ σ : Equiv.Perm {i // a i = k}, ∀ i, u (σ i).val = -u i.val := by
  obtain ⟨σ,ha,hu⟩ := h
  refine ⟨{ toFun := fun i ↦ ⟨σ i.val, (ha i.val).trans i.property⟩
            invFun := fun i ↦ ⟨σ.symm i.val, ?_⟩
            left_inv := fun i ↦ Subtype.ext (σ.symm_apply_apply _)
            right_inv := fun i ↦ Subtype.ext (σ.apply_symm_apply _) },fun i ↦ hu i.val⟩
  rw [← ha (σ.symm i.val),σ.apply_symm_apply,i.property]

/-- One complete ordered list of the exponents in a nonempty fibre. -/
structure OrderedExponents (a : I → L) (u : I → ℝ) (k : Set.range a) where
  n : ℕ
  index : Fin (n+1) ≃ {i // a i = k.val}
  order : Antitone fun j ↦ u (index j).val
  symmetry (j) : u (index (Fin.rev j)).val = -u (index j).val

theorem SymmetricExponents.ordered (h : SymmetricExponents a u) (k : Set.range a) :
    Nonempty (OrderedExponents a u k) := by
  let B := {i : I // a i = k.val}
  obtain ⟨i,hi⟩ := k.property
  letI : Nonempty B := ⟨⟨i,hi⟩⟩
  let n := Fintype.card B - 1
  have hn : n + 1 = Fintype.card B := Nat.sub_add_cancel (Fintype.card_pos (α := B))
  let b : Fin (n+1) ≃ B := (Fintype.equivFinOfCardEq hn.symm).symm
  let v : Fin (n+1) → ℝ := fun j ↦ -u (b j).val
  let e := (Tuple.sort v).trans b
  have he : Antitone fun j ↦ u (e j).val := by
    intro l r hlr
    exact neg_le_neg_iff.mp (Tuple.monotone_sort v hlr)
  obtain ⟨σ,hσ⟩ := h.restrict k.val
  let ρ := (e.trans σ).trans e.symm
  refine ⟨⟨n, e, he, symmetric_of_antitone _ he ρ ?_⟩⟩
  intro j
  change u (e (e.symm (σ (e j)))).val = -u (e j).val
  rw [e.apply_symm_apply,hσ]

namespace OrderedExponents
variable {k : Set.range a} (B : OrderedExponents a u k)

def factor (d : FactorKind) : Factor :=
  ⟨d, B.n, fun i ↦ u (B.index i).val, B.order, B.symmetry⟩

theorem card : Fintype.card {i // a i = k.val} = B.n + 1 := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr B.index).symm

end OrderedExponents
end ClassicalFPP.SectionNine
