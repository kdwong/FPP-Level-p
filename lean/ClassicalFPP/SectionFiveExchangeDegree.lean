import ClassicalFPP.SectionFiveExchangeMaps
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! The finite-dimensional symmetric powers in the quaternionic exchange. -/

noncomputable section
open MvPolynomial
open scoped TensorProduct BigOperators Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem exchangePolynomial_homogeneous (M : Matrix J J ℂ) {n : ℕ}
    (p : MvPolynomial J ℂ) (hp : p.IsHomogeneous n) :
    (SplitSymplecticEnd.definingDerivation M p).IsHomogeneous n := by
  cases n with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp]
    simpa using isHomogeneous_zero (σ := J) (R := ℂ) 0
  | succ n =>
    rw [SplitSymplecticEnd.definingDerivation_eq_sum]
    change (Derivation.coeFnAddMonoidHom
      (∑ i, SplitSymplecticEnd.linearPolynomial (M *ᵥ Pi.single i 1) • pderiv i) p).IsHomogeneous (n + 1)
    rw [map_sum]
    simp only [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
    apply IsHomogeneous.sum
    intro i _
    simpa only [Nat.add_sub_cancel, Nat.add_comm] using
      (SplitSymplecticEnd.linearPolynomial_homogeneous (M *ᵥ Pi.single i 1)).mul hp.pderiv

/-- The actual symmetric power, with its defining matrix Lie algebra action. -/
def exchangePolynomialDegree (n : ℕ) : LieSubmodule ℂ (Matrix J J ℂ) (MvPolynomial J ℂ) where
  __ := homogeneousSubmodule J ℂ n
  lie_mem := by
    intro M p hp
    exact exchangePolynomial_homogeneous M p hp

instance exchangePolynomialDegree_finite (n : ℕ) : Module.Finite ℂ (exchangePolynomialDegree (J := J) n) := by
  change Module.Finite ℂ (homogeneousSubmodule J ℂ n)
  exact (Submodule.fg_iff_finiteDimensional _).mp (homogeneousSubmodule_fg J ℂ n)

/-- The inclusion `Symⁿ(V) ⊗ V → Sym(V) ⊗ V` is equivariant. -/
def exchangeDegreeTensorInclusion (n : ℕ) :
    exchangePolynomialDegree (J := J) n ⊗[ℂ] (J → ℂ) →ₗ⁅ℂ, Matrix J J ℂ⁆
      MvPolynomial J ℂ ⊗[ℂ] (J → ℂ) :=
  TensorProduct.LieModule.map (exchangePolynomialDegree n).incl LieModuleHom.id

end ClassicalFPP.SectionFive
