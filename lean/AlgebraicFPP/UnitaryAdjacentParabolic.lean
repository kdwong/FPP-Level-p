import SharedGK.Modules.Basic

/-! The parabolic at two adjacent slots in the split Borel. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySingular
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I]

/-- Adjacent slots of an ordered direct sum of matrix blocks. -/
structure Adjacent (I J : Type) where
  block : I → J
  index : I → ℕ
  unique : ∀ i j, block i = block j → index i = index j → i = j
  first : I
  last : I
  same : block first = block last
  next : index first + 1 = index last

namespace Adjacent
variable (A : Adjacent I J)

theorem distinct : A.first ≠ A.last := by
  intro e
  have h := A.next
  rw [e] at h
  omega

/-- The matrix support obtained by merging the two adjacent slots. -/
def allows (i j : I) : Prop :=
  A.block i = A.block j ∧ (A.index i ≤ A.index j ∨ i = A.last ∧ j = A.first)

theorem trans {i j k : I} (h : A.allows i j) (e : A.allows j k) : A.allows i k := by
  refine ⟨h.1.trans e.1,?_⟩
  have hn := A.next
  rcases h with ⟨hi,hij|⟨rfl,rfl⟩⟩ <;> rcases e with ⟨hk,hjk|⟨hj,rfl⟩⟩
  · exact .inl (hij.trans hjk)
  · subst j
    by_cases ht : A.index i ≤ A.index A.first
    · exact .inl ht
    exact .inr ⟨A.unique _ _ hi (by omega),rfl⟩
  · by_cases ht : A.index A.last ≤ A.index k
    · exact .inl ht
    exact .inr ⟨rfl,A.unique _ _ hk.symm (by omega)⟩
  exact (A.distinct hj).elim

/-- Matrix support in the parabolic with the single enlarged diagonal block. -/
def Supported (X : Matrix I I ℂ) : Prop := ∀ i j, ¬ A.allows i j → X i j = 0

variable {A} {X Y : Matrix I I ℂ}

theorem Supported.sub (h : A.Supported X) (e : A.Supported Y) : A.Supported (X-Y) := by
  intro i j hij
  rw [Matrix.sub_apply,h i j hij,e i j hij,sub_zero]

theorem Supported.mul (h : A.Supported X) (e : A.Supported Y) : A.Supported (X*Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hi : A.allows i k
  · rw [e k j (fun hk ↦ hij (A.trans hi hk)),mul_zero]
  rw [h _ _ hi,zero_mul]

theorem supported_one (A : Adjacent I J) : A.Supported 1 := by
  intro i j hij
  exact Matrix.one_apply_ne fun h ↦ hij (by subst j; exact ⟨rfl,.inl le_rfl⟩)

end Adjacent

end UnitarySingular

end ClassicalFPP
