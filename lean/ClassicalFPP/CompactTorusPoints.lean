import ClassicalFPP.RationalCompactForms
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open WithConv MeasureTheory
open scoped ENNReal

namespace ClassicalFPP.CompactTorus

universe u

variable (d : Type*) [Fintype d]

private local instance : T2Space (Multiplicative (UnitAddTorus d)) :=
  inferInstanceAs (T2Space (UnitAddTorus d))
private local instance : MeasurableSpace (Multiplicative (UnitAddTorus d)) :=
  borel (Multiplicative (UnitAddTorus d))
private local instance : BorelSpace (Multiplicative (UnitAddTorus d)) := ⟨rfl⟩

private def character (t : UnitAddTorus d) : Multiplicative (d → ℤ) →* ℂ where
  toFun m := UnitAddTorus.mFourier m.toAdd t
  map_one' := by simp [UnitAddTorus.mFourier_zero]
  map_mul' m n := UnitAddTorus.mFourier_add

/-- Evaluation of a Laurent polynomial on the compact torus. -/
def evaluation (t : UnitAddTorus d) : AddMonoidAlgebra ℂ (d → ℤ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (d → ℤ) (character d t)

@[simp] theorem evaluation_single (t : UnitAddTorus d) (m : d → ℤ) (z : ℂ) :
    evaluation d t (AddMonoidAlgebra.single m z) = z * UnitAddTorus.mFourier m t :=
  AddMonoidAlgebra.lift_single ..

private def characters : Multiplicative (UnitAddTorus d) →*
    (Multiplicative (d → ℤ) →* ℂ) where
  toFun t := character d t.toAdd
  map_one' := by
    ext m
    simp [character, UnitAddTorus.mFourier]
  map_mul' t s := by
    ext m
    simp [character, UnitAddTorus.mFourier, fourier_apply,
      AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

/-- Compact torus evaluation preserves the Hopf-algebra point multiplication. -/
def pointHom : Multiplicative (UnitAddTorus d) →*
    WithConv (AddMonoidAlgebra ℂ (d → ℤ) →ₐ[ℂ] ℂ) :=
  (AddMonoidAlgebra.liftMulEquiv (R := ℂ) (M := d → ℤ) (A := ℂ)).toMonoidHom.comp (characters d)

@[simp] theorem pointHom_apply (t : Multiplicative (UnitAddTorus d)) :
    (pointHom d t).ofConv = evaluation d t.toAdd := rfl

/-- Every Laurent polynomial restricts to a continuous function on the compact torus. -/
theorem continuous_evaluation (a : AddMonoidAlgebra ℂ (d → ℤ)) :
    Continuous (fun t : UnitAddTorus d ↦ evaluation d t a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simpa only [map_zero] using (continuous_const : Continuous fun _ : UnitAddTorus d ↦ (0 : ℂ))
  | add a b ha hb =>
    apply (ha.add hb).congr
    intro t
    exact (map_add (evaluation d t) a b).symm
  | single m z =>
    apply (continuous_const.mul (UnitAddTorus.mFourier m).continuous).congr
    intro t
    exact (evaluation_single d t m z).symm

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Compact torus evaluations separate all elements of its complex Laurent algebra. -/
theorem evaluation_separating : RationalComodule.SeparatingPointFamily (evaluation d) := by
  have hli : LinearIndependent ℂ (UnitAddTorus.mFourier (d := d)) :=
    LinearIndependent.of_comp (ContinuousMap.toLp 2 volume ℂ).toLinearMap
      UnitAddTorus.orthonormal_mFourier.linearIndependent
  intro a b h
  apply AddMonoidAlgebra.coeff_injective
  apply (linearIndependent_iff_injective_finsuppLinearCombination.mp hli)
  change Finsupp.linearCombination ℂ UnitAddTorus.mFourier a.coeff =
    Finsupp.linearCombination ℂ UnitAddTorus.mFourier b.coeff
  ext t
  have ht := h t
  simp only [evaluation, AddMonoidAlgebra.lift_apply] at ht
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, character, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd] using ht

/-- The complex torus coordinate Hopf algebra is linearly reductive, without a density assumption. -/
theorem isLinearlyReductive : RationalComodule.IsLinearlyReductive.{u}
    (AddMonoidAlgebra ℂ (d → ℤ)) :=
  CompactHecke.isLinearlyReductive_of_compactPoints (pointHom d)
    (continuous_evaluation d) (fun a b h ↦ evaluation_separating d a b (fun t ↦ h (.ofAdd t)))

end ClassicalFPP.CompactTorus
