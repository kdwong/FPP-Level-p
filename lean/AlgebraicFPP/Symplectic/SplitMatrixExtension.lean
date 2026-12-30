import ClassicalFPP.SectionFourZeroFactorInclusion

/-! Extension by zero along the ordered axes of a symplectic summand. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096


abbrev SpLie (n : ℕ) := ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
abbrev Paired (n : ℕ) := Fin n ⊕ Fin n

variable {n p q : ℕ}
abbrev spMatrix (X : SpLie n) : Matrix (Paired n) (Paired n) ℂ :=
  (symplecticComplexification X).val

/-- The two copies of the selected axes carry precisely the smaller
matrix, and every entry outside those rows and columns vanishes. -/
structure ExtendsOn (a : Fin p → Fin n) (X : SpLie n) (Y : SpLie p) : Prop where
  entry : ∀ i j, spMatrix X (Sum.map a a i) (Sum.map a a j) = spMatrix Y i j
  support : ∀ i j, spMatrix X i j ≠ 0 →
    ∃ u v, Sum.map a a u = i ∧ Sum.map a a v = j

namespace ExtendsOn
variable {a : Fin p → Fin n} {b : Fin q → Fin p} {X X' : SpLie n}
  {Y : SpLie p} {Z : SpLie q}

theorem unique (h : ExtendsOn a X Y) (h' : ExtendsOn a X' Y) : X = X' := by
  apply (symplecticComplexification (I := Fin n)).injective
  apply Subtype.ext
  change spMatrix X = spMatrix X'
  ext i j
  by_cases hm : ∃ u v, Sum.map a a u = i ∧ Sum.map a a v = j
  · obtain ⟨u,v,rfl,rfl⟩ := hm
    exact (h.entry u v).trans (h'.entry u v).symm
  have h₁ : spMatrix X i j = 0 := Classical.byContradiction fun hn ↦ hm (h.support i j hn)
  have h₂ : spMatrix X' i j = 0 := Classical.byContradiction fun hn ↦ hm (h'.support i j hn)
  exact h₁.trans h₂.symm

theorem trans (h : ExtendsOn a X Y) (k : ExtendsOn b Y Z) :
    ExtendsOn (a ∘ b) X Z := by
  have comp (i : Paired q) : Sum.map (a ∘ b) (a ∘ b) i =
      Sum.map a a (Sum.map b b i) := by cases i <;> rfl
  constructor
  · intro i j
    rw [comp,comp,h.entry,k.entry]
  · intro i j hij
    obtain ⟨u,v,rfl,rfl⟩ := h.support i j hij
    rw [h.entry] at hij
    obtain ⟨s,t,rfl,rfl⟩ := k.support u v hij
    exact ⟨s,t,comp s,comp t⟩

theorem first (e : Fin n ≃ Fin p ⊕ Fin q)
    (h : spMatrix X = (compactLeviProductMatrixReindex e ℂ).symm
      (Matrix.fromBlocks (spMatrix Y) 0 0 0)) :
    ExtendsOn (fun i ↦ e.symm (.inl i)) X Y := by
  let t := (Equiv.sumCongr e e).trans (Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q))
  let f (i : Fin p) := e.symm (.inl i)
  have ht (i : Paired p) : t (Sum.map f f i) = .inl i := by
    cases i <;> simp [t,f]
  have hv (i j : Paired n) : spMatrix X i j =
      Matrix.fromBlocks (spMatrix Y) 0 0 0 (t i) (t j) := by
    rw [h]
    rfl
  change ExtendsOn f X Y
  constructor
  · intro i j
    rw [hv,ht,ht]
    rfl
  · intro i j hij
    rw [hv] at hij
    cases hi : t i with
    | inr u => cases hj : t j <;> simp [hi,hj] at hij
    | inl u =>
      cases hj : t j with
      | inr v => simp [hi,hj] at hij
      | inl v =>
        exact ⟨u,v,t.injective ((ht u).trans hi.symm),t.injective ((ht v).trans hj.symm)⟩

end ExtendsOn

/-- The zero factor of a Levi acts by extending the original symplectic
matrix by zero along the increasing enumeration of the zero fibre. -/
theorem zero_extends (c : Fin n → ℝ) (x : SpLie (contentLevelIndexSet c 0).card) :
    ExtendsOn (contentLevelIndex c 0) (zeroFactorProductLieEquiv c (x,0)).val x := by
  let e := zeroFirstProductAxes c
  have ha : (contentLevelIndex c 0 : Fin (contentLevelIndexSet c 0).card → Fin n) =
      fun i ↦ e.symm (.inl i) := funext fun i ↦ (zeroFirstProductAxes_zero c i).symm
  rw [ha]
  apply ExtendsOn.first e
  let s := c ∘ e.symm ∘ Sum.inl
  let hs : s = 0 := zeroFirstProductAxes_zero_grading c
  let y := zeroGradeLieEquiv s hs x
  change contentLeviMatrix (contentLeviProductLieJoin c e (y,0)) = _
  rw [contentLeviProductLieJoin_matrix]
  have hy : contentLeviMatrix y = spMatrix x := by
    change (symplecticComplexification (zeroGradeLieEquiv s hs x).val).val = _
    rw [zeroGradeLieEquiv_val]
  have hz : contentLeviMatrix
      (0 : originalGradedLevi (nonzeroContentIndexSet c).card (c ∘ e.symm ∘ Sum.inr)) = 0 := by
    change (symplecticComplexification (0 : SpLie (nonzeroContentIndexSet c).card)).val = _
    rw [map_zero]
    rfl
  rw [hy,hz]

end Retained

end ClassicalFPP.SectionFour
