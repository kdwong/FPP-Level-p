import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureBlockCentralizer
import Mathlib.Tactic.LinearCombination

/-! A rectangular diagonal with distinct nonzero squared entries
and at most one unused axis has trivial infinitesimal stabilizer. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing


variable {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

private theorem skew_vanishes_on_diagonal {U : Matrix L L ℂ} (hu : U.transpose = -U)
    (i : L) : U i i = 0 := by
  have he : U i i = -U i i := congrFun (congrFun hu i) i
  have h : (2 : ℂ) * U i i = 0 := by linear_combination he
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem RegularRectangle.of_distinct (M : Matrix L R ℂ) (f : R ↪ L) (z : R → ℂ)
    (hM : ∀ a i, M a i = if a = f i then z i else 0)
    (hz : ∀ i, z i ≠ 0) (hs : Function.Injective fun i ↦ z i * z i)
    (hf : ∀ a b, a ∉ Set.range f → b ∉ Set.range f → a = b) :
    RegularRectangle M := by
  intro U V hu hv h
  have he (a : L) (i : R) : U a (f i) * z i = (M * V) a i := by
    rw [← h,Matrix.mul_apply,Finset.sum_eq_single (f i)]
    · rw [hM,if_pos rfl]
    · intro b _ hb
      rw [hM,if_neg hb,mul_zero]
    · simp
  have hp (i j : R) : U (f i) (f j) * z j = z i * V i j := by
    rw [he,Matrix.mul_apply,Finset.sum_eq_single i]
    · rw [hM,if_pos rfl]
    · intro k _ hk
      rw [hM,if_neg (f.injective.ne (Ne.symm hk)),zero_mul]
    · simp
  have hV : V = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      exact skew_vanishes_on_diagonal hv i
    have hu' : U (f j) (f i) = -U (f i) (f j) := congrFun (congrFun hu (f i)) (f j)
    have hv' : V j i = -V i j := congrFun (congrFun hv i) j
    have ha := hp j i
    rw [hu',hv',neg_mul,mul_neg,neg_inj] at ha
    have heq : (z i * z i - z j * z j) * V i j = 0 := by
      linear_combination z j * ha - z i * hp i j
    exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr (hs.ne hij))
  have hcol (a : L) (i : R) : U a (f i) = 0 := by
    have hh := he a i
    rw [hV,Matrix.mul_zero,Matrix.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_right (hz i)
  refine ⟨?_,hV⟩
  ext a b
  by_cases hb : b ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hb
    exact hcol a i
  by_cases ha : a ∈ Set.range f
  · obtain ⟨i,rfl⟩ := ha
    have heq : U (f i) b = -U b (f i) := congrFun (congrFun hu b) (f i)
    rw [heq,hcol,neg_zero,Matrix.zero_apply]
  · rw [hf a b ha hb]
    exact skew_vanishes_on_diagonal hu b

end ClassicalFPP.SectionSix
