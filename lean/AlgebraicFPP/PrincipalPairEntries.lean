import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedLines

/-! The absence of one-axis roots for disjoint pairs filling the defining space. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PairedLines
variable {ι J : Type} [Fintype J] [DecidableEq J] (R : PairedLines ι J)


theorem separates_blocks (i : ι) {X : Matrix J J ℂ} (h : ⁅R.axis i,X⁆ = 0)
    (p q : J) (hp : p = R.u i ∨ p = R.v i)
    (hq : q ≠ R.u i ∧ q ≠ R.v i) : X p q = 0 ∧ X q p = 0 := by
  have hs := (Commute.pow_left (show Commute (R.axis i) X from
    sub_eq_zero.mp h) 2).eq
  rw [pow_two,R.square] at hs
  have hf := Matrix.ext_iff.mpr hs p q
  have hg := Matrix.ext_iff.mpr hs q p
  rcases hp with rfl|rfl <;>
    simp [add_mul,mul_add,
      R.disjoint,Ne.symm (R.disjoint i i),hq.1,hq.2,Ne.symm hq.1,Ne.symm hq.2] at hf hg <;>
    exact ⟨hf,hg.symm⟩

theorem pair_entry (i l : ι) {X : Matrix J J ℂ} (hz : ∀ p, X p p = 0) :
    ⁅R.axis l,X⁆ (R.u i) (R.v i) = 0 ∧ ⁅R.axis l,X⁆ (R.v i) (R.u i) = 0 := by
  by_cases h : i = l
  · subst l
    simp [Ring.lie_def,axis,symmetricUnit,add_mul,mul_add,R.disjoint,Ne.symm (R.disjoint i i),hz]
  simp [Ring.lie_def,axis,symmetricUnit,add_mul,mul_add,R.disjoint,Ne.symm (R.disjoint l i),Ne.symm (R.disjoint i l),h,Ne.symm h]


theorem no_single (hfull : ∀ p, ∃ i, p = R.u i ∨ p = R.v i)
    {X : Matrix J J ℂ} (hz : ∀ p, X p p = 0)
    {l : ι} (h₀ : ∀ i, i ≠ l → ⁅R.axis i,X⁆ = 0)
    {z : ℂ} (hn : z ≠ 0) (he : ⁅R.axis l,X⁆ = z • X) : X = 0 := by
  have hd (i : ι) : X (R.u i) (R.v i) = 0 ∧ X (R.v i) (R.u i) = 0 := by
    have h := R.pair_entry i l hz
    rw [he,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at h
    exact ⟨(mul_eq_zero.mp h.1).resolve_left hn,(mul_eq_zero.mp h.2).resolve_left hn⟩
  have ho (i j : ι) (p q : J) (hne : i ≠ j) (hp : p = R.u i ∨ p = R.v i)
      (hq : q = R.u j ∨ q = R.v j) (hi : i ≠ l) : X p q = 0 ∧ X q p = 0 := by
    apply R.separates_blocks i (h₀ i hi) p q hp
    rcases hq with rfl|rfl
    · exact ⟨R.u.injective.ne (Ne.symm hne),R.disjoint _ _⟩
    exact ⟨Ne.symm (R.disjoint _ _),R.v.injective.ne (Ne.symm hne)⟩
  ext p q
  obtain ⟨i,hi⟩ := hfull p
  obtain ⟨j,hj⟩ := hfull q
  by_cases h : i = j
  · subst j
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact hz _
    · exact (hd i).1
    · exact (hd i).2
    · exact hz _
  by_cases hl : i = l
  · exact (ho j i q p (Ne.symm h) hj hi (hl ▸ Ne.symm h : j ≠ l)).2
  exact (ho i j p q h hi hj hl).1

#print axioms no_single
end PairedLines
end ClassicalFPP.OrdinaryGrading
