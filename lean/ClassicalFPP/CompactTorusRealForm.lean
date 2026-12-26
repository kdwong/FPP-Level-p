import ClassicalFPP.RetainedTwistedGroupAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.CompactTorus

private theorem real_aut_cases (γ : ℂ ≃ₐ[ℝ] ℂ) : γ = 1 ∨ γ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj γ.toAlgHom with h | h
  · left; exact AlgEquiv.coe_toAlgHom_injective h
  · right; exact AlgEquiv.coe_toAlgHom_injective h

private theorem conj_ne_one : Complex.conjAe ≠ (1 : ℂ ≃ₐ[ℝ] ℂ) := by
  intro h
  have hi := congrArg (fun γ : ℂ ≃ₐ[ℝ] ℂ ↦ (γ Complex.I).im) h
  norm_num at hi

private theorem conj_mul_conj : Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) := by
  ext z
  simp

variable (M : Type) [AddCommGroup M]

/-- Complex conjugation acts by negation on the compact torus character lattice. -/
def latticeAction : (ℂ ≃ₐ[ℝ] ℂ) →* Multiplicative (AddAut M) := by
  classical
  exact {
  toFun γ := if γ = 1 then 1 else Multiplicative.ofAdd (AddEquiv.neg M)
  map_one' := if_pos rfl
  map_mul' γ δ := by
    rcases real_aut_cases γ with rfl | rfl <;> rcases real_aut_cases δ with rfl | rfl
    · simp
    · simp
    · simp
    · simp only [conj_mul_conj, if_neg conj_ne_one]
      apply Multiplicative.toAdd.injective
      ext m
      simp [AddAut.add_apply] }

@[simp] theorem latticeAction_conj (m : M) :
    Langlands.Tori.latticeAut ℝ ℂ M (latticeAction M) Complex.conjAe m = -m := by
  simp [Langlands.Tori.latticeAut, latticeAction, conj_ne_one]

/-- The real coordinate Hopf algebra obtained by conjugation and lattice negation. -/
abbrev realAlgebra := Langlands.Tori.twistedGroupAlgebra ℝ ℂ M (latticeAction M)

private local instance : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

instance realAlgebraHopf : HopfAlgebra ℝ (realAlgebra M) :=
  Langlands.Tori.twistedGroupAlgebraHopf ℝ ℂ M (latticeAction M)

@[reducible] instance realAlgebraAlgebra : Algebra ℝ (realAlgebra M) :=
  (realAlgebraHopf M).toAlgebra

@[reducible] instance realAlgebraModule : Module ℝ (realAlgebra M) :=
  (realAlgebraHopf M).toAlgebra.toModule

instance realAlgebraCoalgebra : Coalgebra ℝ (realAlgebra M) :=
  (realAlgebraHopf M).toCoalgebra

set_option backward.isDefEq.respectTransparency false in
/-- Complexification of the compact real form is the Laurent group algebra. -/
def realBaseChange :
    letI := realAlgebraHopf M
    (ℂ ⊗[ℝ] realAlgebra M) ≃ₐc[ℂ] AddMonoidAlgebra ℂ M :=
  Langlands.Tori.twistedGroupAlgebraBaseChange ℝ ℂ M (latticeAction M)

@[simp] theorem realBaseChange_tmul (z : ℂ) (a : realAlgebra M) :
    realBaseChange M (z ⊗ₜ[ℝ] a) = z • (a : AddMonoidAlgebra ℂ M) := rfl

end ClassicalFPP.CompactTorus
