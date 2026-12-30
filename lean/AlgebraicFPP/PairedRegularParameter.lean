import SharedGK.Modules.Basic
import ClassicalFPP.SectionNineRealMatrices
import ClassicalFPP.SectionNineMatrices

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

def standardAxis (i : Fin n) : ℂ := (n:ℂ) - (i.val:ℂ)

theorem axis_order : StrictAnti fun i : Fin n ↦ (standardAxis i).re := by
  intro i j hij
  simp only [standardAxis,Complex.sub_re,Complex.natCast_re]
  exact sub_lt_sub_left (by exact_mod_cast (show i.val < j.val from hij)) _

theorem axis_positive (i : Fin n) : 0 < (standardAxis i).re := by
  simp only [standardAxis,Complex.sub_re,Complex.natCast_re,sub_pos]
  exact_mod_cast i.isLt

theorem axes_injective {u : Fin n → ℂ} (ho : StrictAnti fun i ↦ (u i).re)
    (hp : ∀ i, 0 < (u i).re) :
    Function.Injective (fun i ↦ (SectionEight.diagonalEntries u i).re) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (ho.injective h)
  · change (u i).re = (-(u j)).re at h
    rw [Complex.neg_re] at h
    exact False.elim ((ne_of_gt ((neg_neg_of_pos (hp j)).trans (hp i))) h)
  · change (-(u i)).re = (u j).re at h
    rw [Complex.neg_re] at h
    exact False.elim ((ne_of_lt ((neg_neg_of_pos (hp i)).trans (hp j))) h)
  · change (-(u i)).re = (-(u j)).re at h
    rw [Complex.neg_re,Complex.neg_re,neg_inj] at h
    exact congrArg Sum.inr (ho.injective h)

namespace TypeBD
variable {odd : Bool}

theorem axes_injective {u : Fin n → ℂ} (ho : StrictAnti fun i ↦ (u i).re)
    (hp : ∀ i, 0 < (u i).re) :
    Function.Injective (fun i ↦ (entries (odd := odd) u i).re) := by
  have hn (i : Fin n ⊕ Fin n) : (SectionEight.diagonalEntries u i).re ≠ 0 := by
    rcases i with i|i
    · exact (hp i).ne'
    · change (-(u i)).re ≠ 0
      rw [Complex.neg_re]
      exact (neg_neg_of_pos (hp i)).ne
  rintro (i|i) (j|j) h
  · have hs : Subsingleton (Fin odd.toNat) := by
      cases odd
      · change Subsingleton (Fin 0); infer_instance
      · change Subsingleton (Fin 1); infer_instance
    exact congrArg Sum.inl (Subsingleton.elim i j)
  · exact False.elim (hn j h.symm)
  · exact False.elim (hn i h)
  · exact congrArg Sum.inr (SectionNine.axes_injective ho hp h)
end TypeBD
end ClassicalFPP.SectionNine
