import SharedGK.Modules.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RepresentationTheory.Basic

/-! The actual determinant-one sign subgroup and its exterior characters,
as used in the multiplicity calculation of Lemma 6.3. -/

noncomputable section
open scoped Classical BigOperators

namespace ClassicalFPP.SectionSix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The determinant of a diagonal matrix with entries in `{1,-1}`. -/
def axisSignDet : (I → ℤˣ) →* ℤˣ where
  toFun s := ∏ i, s i
  map_one' := by simp
  map_mul' s t := by simp [Finset.prod_mul_distrib]

/-- The diagonal sign subgroup of the special orthogonal group. -/
def evenAxisSigns (I : Type*) [Fintype I] : Subgroup (I → ℤˣ) := axisSignDet.ker

/-- The sign character prescribed on the axes in a subset. -/
def axisCharacter (S : Finset I) : evenAxisSigns I →* ℤˣ where
  toFun s := ∏ i ∈ S, s.val i
  map_one' := by simp
  map_mul' s t := by simp [Finset.prod_mul_distrib]

/-- Reflection in two axes, with repetitions cancelling. -/
def axisPairFlip (a b : I) : evenAxisSigns I :=
  ⟨fun i ↦ (if i = a then -1 else 1) * (if i = b then -1 else 1), by
    change (∏ i : I, (if i = a then (-1 : ℤˣ) else 1) *
      (if i = b then (-1 : ℤˣ) else 1)) = 1
    rw [Finset.prod_mul_distrib]
    simp⟩

theorem axisCharacter_pairFlip (S : Finset I) (a b : I) :
    axisCharacter S (axisPairFlip a b) =
      (if a ∈ S then (-1 : ℤˣ) else 1) * (if b ∈ S then (-1 : ℤˣ) else 1) := by
  change (∏ i ∈ S, (if i = a then (-1 : ℤˣ) else 1) *
    (if i = b then (-1 : ℤˣ) else 1)) = _
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq']

/-- Complementary axis characters agree on the determinant-one subgroup. -/
theorem axisCharacter_compl (S : Finset I) : axisCharacter Sᶜ = axisCharacter S := by
  apply MonoidHom.ext
  intro s
  have hd : (∏ i : I, s.val i) = 1 := s.property
  have hp : axisCharacter S s * axisCharacter Sᶜ s = 1 :=
    (Finset.prod_mul_prod_compl S s.val).trans hd
  have hz : ((axisCharacter S s : ℤˣ) : ℤ) * ((axisCharacter Sᶜ s : ℤˣ) : ℤ) = 1 :=
    congrArg (fun u : ℤˣ ↦ (u : ℤ)) hp
  exact Units.ext (Int.eq_of_mul_eq_one hz).symm

/-- The determinant relation is the only equality among axis characters. -/
theorem axisCharacter_eq_iff (S T : Finset I) :
    axisCharacter S = axisCharacter T ↔ S = T ∨ S = Tᶜ := by
  constructor
  · intro h
    by_cases hI : Nonempty I
    · let a : I := Classical.choice hI
      by_cases ha : (a ∈ S ↔ a ∈ T)
      · left
        apply Finset.ext
        intro i
        have hh := DFunLike.congr_fun h (axisPairFlip a i)
        rw [axisCharacter_pairFlip, axisCharacter_pairFlip] at hh
        have hz := congrArg (fun u : ℤˣ ↦ (u : ℤ)) hh
        by_cases haS : a ∈ S <;> by_cases haT : a ∈ T <;>
          by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
          norm_num [haS, haT, hiS, hiT] at hz <;> tauto
      · right
        apply Finset.ext
        intro i
        simp only [Finset.mem_compl]
        have hh := DFunLike.congr_fun h (axisPairFlip a i)
        rw [axisCharacter_pairFlip, axisCharacter_pairFlip] at hh
        have hz := congrArg (fun u : ℤˣ ↦ (u : ℤ)) hh
        by_cases haS : a ∈ S <;> by_cases haT : a ∈ T <;>
          by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
          norm_num [haS, haT, hiS, hiT] at hz <;> tauto
    · left
      apply Finset.ext
      intro i
      exact False.elim (hI ⟨i⟩)
  · rintro (rfl | rfl)
    · rfl
    · exact axisCharacter_compl T

end ClassicalFPP.SectionSix
