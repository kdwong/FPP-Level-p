import ClassicalFPP.PairedMatrixSupport
import ClassicalFPP.SectionSixOrthogonalBasis

/-! A change of basis on individual pairs preserves support on a union
of pairs, including the singleton summands. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix
open CompactFactor

variable {J : Type} [Fintype J] [DecidableEq J]
  {o : J → J} {X Y A B : Matrix J J ℂ} {s : Set J}

def PairedEntries (o : J → J) (A : Matrix J J ℂ) : Prop :=
  ∀ i j, A i j ≠ 0 → i = j ∨ i = o j

theorem PairedEntries.membership (h : PairedEntries o A) (hs : ∀ i, o i ∈ s ↔ i ∈ s)
    {i j : J} (hij : A i j ≠ 0) : i ∈ s ↔ j ∈ s := by
  rcases h i j hij with rfl|rfl
  · rfl
  exact hs _

theorem PairedEntries.change (hA : PairedEntries o A) (hB : PairedEntries o B)
    (hs : ∀ i, o i ∈ s ↔ i ∈ s) (h : Supported s X) : Supported s (A * X * B) := by
  intro i j he
  rw [Matrix.mul_apply] at he
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hik := left_ne_zero_of_mul hk
  rw [Matrix.mul_apply] at hik
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hik
  obtain ⟨h₁,h₂⟩ := h l k (right_ne_zero_of_mul hl)
  exact ⟨(hA.membership hs (left_ne_zero_of_mul hl)).mpr h₁,
    (hB.membership hs (right_ne_zero_of_mul hk)).mp h₂⟩

theorem PairedEntries.conjugate (hA : PairedEntries o A) (hB : PairedEntries o B)
    (hs : ∀ i, o i ∈ s ↔ i ∈ s) (hab : A * B = 1)
    (hy : ∀ i j, Y i j = conj (X i j))
    (h : Supported s (B * X * A)) : Supported s (B * Y * A) := by
  have hx : Supported s X := by
    have hh := hA.change hB hs h
    rwa [← Matrix.mul_assoc A _ A,← Matrix.mul_assoc A B X,hab,
      Matrix.one_mul,Matrix.mul_assoc X A B,hab,Matrix.mul_one] at hh
  apply hB.change hA hs
  intro i j he
  exact hx i j (fun hz ↦ he (by rw [hy,hz,map_zero]))

end ClassicalFPP.SectionSix
