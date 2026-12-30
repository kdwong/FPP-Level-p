import SharedGK.Modules.Basic
import AlgebraicFPP.SymmetricExponents

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionNine

variable {I L : Type} [Fintype I] {a : I → L} {u : I → ℝ}

/-- Pair the exponents separately within every angular or sign degree.
The resulting involution respects the actual positions of the entries,
even when equal exponents occur with multiplicity. -/
theorem SymmetricExponents.of_reversal
    (h : ∀ k : Set.range a, ∃ (n : ℕ) (e : Fin (n+1) ≃ {i // a i = k.val}),
      ∀ j, u (e j.rev).val = -u (e j).val) : SymmetricExponents a u := by
  choose n e he using h
  let k : I → Set.range a := fun i ↦ ⟨a i,i,rfl⟩
  let r (b : Set.range a) (i : {i // a i = b.val}) :=
    e b (((e b).symm i).rev)
  let p (i : I) := (r (k i) ⟨i,rfl⟩).val
  have hp (b : Set.range a) (i : {i // a i = b.val}) : p i.val = (r b i).val := by
    obtain ⟨j,hj⟩ := i
    have hbj : k j = b := Subtype.ext hj
    subst b
    rfl
  have ht : Function.Involutive p := by
    intro i
    change p (r (k i) ⟨i,rfl⟩).val = _
    rw [hp]
    simp [r]
  refine ⟨ht.toPerm,fun i ↦ (r (k i) ⟨i,rfl⟩).property,fun i ↦ ?_⟩
  change u (r (k i) ⟨i,rfl⟩).val = _
  simpa only [Equiv.apply_symm_apply] using he (k i) ((e (k i)).symm ⟨i,rfl⟩)

end ClassicalFPP.SectionNine
