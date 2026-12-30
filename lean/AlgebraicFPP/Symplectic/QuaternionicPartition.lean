import AlgebraicFPP.Symplectic.AxesGrading
import AlgebraicFPP.Symplectic.AxesSignature
import AlgebraicFPP.Symplectic.QuaternionicUpperContent
import AlgebraicFPP.Symplectic.QuaternionicGradingRoots

/-! Partition of a quaternionic symplectic space at a lower set of contents. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix ClassicalFPP.SectionFour Langlands.RealCoveringGroups
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t u v : ℕ}
local notation "I[" a "," b "]" => (Fin a ⊕ Fin b)
local notation "D[" a "," b "]" => (I[a,b] ⊕ I[a,b])
local notation "M[" a "," b "," R "]" => Matrix (D[a,b]) (D[a,b]) R
local notation "ε[" a "," b "]" => signaturePlaneSign (Fin a) (Fin b)

/-- The first axes are prescribed. Their complement is indexed
by two further rows. The grading and signature of the original
space agree with these coordinates. -/
structure AxisPartition (e : I[r,t] → I[p,q]) (w : I[p,q] → ℝ) (z : I[u,v] → ℝ) where
  equiv : I[r,t] ⊕ I[u,v] ≃ I[p,q]
  first : ∀ i, equiv (.inl i) = e i
  grading : Grading equiv w z
  signs : Signs equiv (ε[p,q]) (ε[r,t]) (ε[u,v])

namespace AxisPartition

variable {b : Bool} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
  {f : Fin u ⊕ Fin v → Fin p ⊕ Fin q}

theorem signs_of_rows (he : RowAxes b e) :
    (ε[p,q]) ∘ e = (ε[r,t]) ∨ (ε[p,q]) ∘ e = -(ε[r,t]) := by
  cases b
  · simp only [RowAxes,Bool.false_eq_true,↓reduceIte] at he
    obtain ⟨a,c,_,_,rfl⟩ := he
    left
    funext i
    cases i <;> rfl
  · simp only [RowAxes,↓reduceIte] at he
    obtain ⟨a,c,_,_,rfl⟩ := he
    right
    funext i
    cases i <;> simp [signaturePlaneSign]

theorem complement_bijective {P : I[p,q] → Prop}
    (he : RowAxes b e) (hf : RowAxes false f)
    (h₁ : ∀ i, P i ↔ i ∈ Set.range e) (h₂ : ∀ i, ¬P i ↔ i ∈ Set.range f) :
    Function.Bijective (Sum.elim e f) := by
  have hne (i j) : e i ≠ f j := fun h ↦ (h₂ _).mpr ⟨j,rfl⟩ ((h₁ _).mpr ⟨i,h⟩)
  constructor
  · rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (he.injective hij)
    · exact (hne i j hij).elim
    · exact (hne j i hij.symm).elim
    · exact congrArg Sum.inr (hf.injective hij)
  · intro i
    by_cases h : P i
    · obtain ⟨k,hk⟩ := (h₁ _).mp h
      exact ⟨.inl k,hk⟩
    · obtain ⟨k,hk⟩ := (h₂ _).mp h
      exact ⟨.inr k,hk⟩

open LowerAxes

theorem exists_partition {α : Weight p} {β : Weight q} (hα : Antitone α) (hβ : Antitone β)
    {S : Set ℝ} (hS : IsLowerSet S) (he : RowAxes b e)
    (hsel : ∀ i, quaternionicContentCoordinates α β i ∈ S ↔ i ∈ Set.range e)
    (hn : ¬ Function.Surjective e) :
    ∃ (u v : ℕ) (γ : Weight u) (η : Weight v), Antitone γ ∧ Antitone η ∧
      Nonempty (I[u,v]) ∧ Nonempty (AxisPartition e (cut α β S)
        (quaternionicContentCoordinates γ η)) := by
  obtain ⟨u,v,f,γ,η,hf,hγ,hη,hs,hf'⟩ := upper_rows hα hβ hS
  obtain ⟨a,ha⟩ := upper_content hα hβ hS hf hs hf'
  let s := Equiv.ofBijective (Sum.elim e f) (complement_bijective he hf hsel hf')
  have hleft (i) : cut α β S (e i) = 0 := if_pos ((hsel _).mpr ⟨i,rfl⟩)
  have hright (i) : cut α β S (f i) = quaternionicContentCoordinates α β (f i) :=
    if_neg ((hf' _).mpr ⟨i,rfl⟩)
  have hsgn : (ε[p,q]) ∘ f = ε[u,v] := by
    simp only [RowAxes,Bool.false_eq_true,↓reduceIte] at hf
    obtain ⟨x,y,_,_,rfl⟩ := hf
    funext i
    cases i <;> rfl
  have hne : Nonempty (I[u,v]) := by
    by_contra h
    apply hn
    intro i
    change i ∈ Set.range e
    rw [← hsel]
    by_contra hn'
    obtain ⟨j,_⟩ := (hf' i).mp hn'
    exact h ⟨j⟩
  refine ⟨u,v,γ,η,hγ,hη,hne,⟨⟨s,fun _ ↦ rfl,
    ⟨hleft,?_,quaternionicContentCoordinates_pos hγ hη,?_⟩,⟨signs_of_rows he,hsgn⟩⟩⟩⟩
  · intro i
    change 0 < cut α β S (f i)
    rw [hright]
    exact quaternionicContentCoordinates_pos hα hβ _
  · intro i j
    change cut α β S (f i) = cut α β S (f j) ↔ _
    rw [hright,hright,ha,ha,add_left_inj]

end AxisPartition
end ClassicalFPP.SectionFive
