import ClassicalFPP.SectionFiveExchangeSymplectic
import ClassicalFPP.SectionFiveExchangeDegree

/-! Restriction of the exchange to finite-dimensional symmetric powers. -/

noncomputable section
open MvPolynomial
open scoped TensorProduct Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem exchangeModification_degree (D : Matrix J J ℂ) (n : ℕ)
    (t : exchangePolynomialDegree (J := J) n ⊗[ℂ] (J → ℂ)) :
    exchangeModification D (exchangeDegreeTensorInclusion n t) ∈ exchangePolynomialDegree (n + 1) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    change (exchangeModification D (exchangeDegreeTensorInclusion n (x + y))).IsHomogeneous (n + 1)
    simpa only [map_add] using hx.add hy
  | tmul p v =>
    change (p.val * SplitSymplecticEnd.linearPolynomial (D *ᵥ v)).IsHomogeneous (n + 1)
    exact p.property.mul (SplitSymplecticEnd.linearPolynomial_homogeneous _)

/-- The homogeneous simultaneous kernel inside `Symⁿ(V) ⊗ V`. -/
def exchangeDegreeHook (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    LieSubmodule ℂ (exchangeSymplecticLie I)
      (exchangePolynomialDegree (J := I ⊕ I) n ⊗[ℂ] (I ⊕ I → ℂ)) :=
  (exchangeHook I).comap ((exchangeDegreeTensorInclusion n).restrictLie (exchangeSymplecticLie I))

instance exchangeDegreeHook_finite (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    Module.Finite ℂ (exchangeDegreeHook I n) := inferInstance

/-- Inclusion of the homogeneous kernel into the full polynomial kernel. -/
def exchangeDegreeHookInclusion (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    exchangeDegreeHook I n →ₗ⁅ℂ, exchangeSymplecticLie I⁆ exchangeHook I :=
  LieModuleHom.codRestrict (exchangeHook I)
    (((exchangeDegreeTensorInclusion n).restrictLie (exchangeSymplecticLie I)).comp
      (exchangeDegreeHook I n).incl) (fun w ↦ w.property)

def exchangeFiniteTransitionRaw (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    exchangeNoncompact I ⊗[ℂ] exchangeDegreeHook I n →ₗ⁅ℂ, exchangeSymplecticLie I⁆
      MvPolynomial (I ⊕ I) ℂ :=
  (exchangeTransition I).comp
    (TensorProduct.LieModule.map LieModuleHom.id (exchangeDegreeHookInclusion I n))

/-- The exchange is a map between the actual finite-dimensional symplectic
modules `p ⊗ ker → Sym^(n+1)(V)`. -/
def exchangeFiniteTransition (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    exchangeNoncompact I ⊗[ℂ] exchangeDegreeHook I n →ₗ⁅ℂ, exchangeSymplecticLie I⁆
      (exchangePolynomialDegree (J := I ⊕ I) (n + 1)).restr (exchangeSymplecticLie I) :=
  LieModuleHom.codRestrict
    ((exchangePolynomialDegree (n + 1)).restr (exchangeSymplecticLie I))
    (exchangeFiniteTransitionRaw I n) (by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        change (exchangeFiniteTransitionRaw I n (x + y)).IsHomogeneous (n + 1)
        simpa only [map_add] using hx.add hy
      | tmul D w =>
        change exchangeModification D.val (exchangeDegreeTensorInclusion n w.val) ∈
          exchangePolynomialDegree (n + 1)
        exact exchangeModification_degree D.val n w.val)

@[simp] theorem exchangeFiniteTransition_tmul (I : Type*) [Fintype I] [DecidableEq I]
    (n : ℕ) (D : exchangeNoncompact I) (w : exchangeDegreeHook I n) :
    (exchangeFiniteTransition I n (D ⊗ₜ[ℂ] w)).val =
      exchangeModification D.val (exchangeDegreeTensorInclusion n w.val) := rfl

end ClassicalFPP.SectionFive
