import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagNumbering
import AlgebraicFPP.IntegralFlagEuclidean
import AlgebraicFPP.SpinLineSymmetry

/-! The pair of Euclidean bases numbered by the real axes. -/
noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000
namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionSeven.Axes

variable (R : IntegralDatum)

def initialBasis : Basis (Fin R.c) ℂ R.SmallSpace :=
  R.euclideanBasis.reindex R.realNumbering

def largeNumbering : R.LargeAxis ≃ Fin (R.c + R.d) :=
  (Equiv.sumCongr R.realNumbering (Equiv.refl _)).trans finSumFinEquiv

def extendedBasis : Basis (Fin (R.c + R.d)) ℂ R.LargeSpace :=
  (Pi.basisFun ℂ _).reindex R.largeNumbering

@[simp] theorem numbered (i : R.Axis) :
    R.initialBasis (R.realNumbering i) = R.euclidean i := by
  simp [initialBasis]

theorem numbered_large (i : R.Axis) :
    R.largeNumbering (.inl i) = firstAxes R.c R.d (R.realNumbering i) := rfl

@[simp] theorem extended (i : R.Axis) :
    R.extendedBasis (firstAxes R.c R.d (R.realNumbering i)) =
      Pi.basisFun ℂ R.LargeAxis (.inl i) := by
  rw [← numbered_large,extendedBasis, Basis.reindex_apply, Equiv.symm_apply_apply]

theorem initial_form (i j : Fin R.c) :
    R.smallForm (R.initialBasis i) (R.initialBasis j) = if i=j then 1 else 0 := by
  obtain ⟨i,rfl⟩ := R.realNumbering.surjective i
  obtain ⟨j,rfl⟩ := R.realNumbering.surjective j
  simp only [numbered,euclidean_form,Equiv.apply_eq_iff_eq]

theorem initial_line (i : Fin R.f) :
    R.initialBasis (R.realNumbering (R.realAxis i)) = R.realVector i := by
  rw [numbered]
  rfl

#print axioms initial_form
end ClassicalFPP.SectionSix.IntegralDatum
