import SharedGK.Modules.Basic
import ClassicalFPP.DeformationGramIdentity
import ClassicalFPP.SectionThreeGramSpecialization

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

private local instance source_additive
    {K E : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ K E) (S : Subrepresentation ρ) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule

open scoped MonoidAlgebra


variable {T V l : Type*} [TopologicalSpace T] [AddCommGroup V] [Module ℂ V]
  [LieRing l] [LieAlgebra ℂ l]

/-- The coefficients of the enveloping action on fixed vectors extend
across a wall of a change of parabolic. The affine variable may be
a continuous function of several real parameters. -/
theorem sorting_coefficient_continuous
    (r : T → ℝ) (t₀ : T) (hr : ContinuousAt r t₀)
    (π : T → UniversalEnvelopingAlgebra ℂ l →ₐ[ℂ] Module.End ℂ V)
    (A B : l → Module.End ℂ V)
    (ha : ∀ t X, π t (ι ℂ X) = A X + (r t : ℂ) • B X)
    (D : UniversalEnvelopingAlgebra ℂ l) (v : V) (f : Module.Dual ℂ V) :
    ContinuousAt (fun t ↦ f (π t D v)) t₀ := by
  obtain ⟨p,hp⟩ := exists_polynomialModule_enveloping_eval r π A B ha D
    (PolynomialModule.single ℂ 0 v)
  simp only [PolynomialModule.eval_single, pow_zero, one_smul] at hp
  have h (q : PolynomialModule ℂ V) :
      ContinuousAt (fun t ↦ f (PolynomialModule.eval (r t : ℂ) q)) t₀ := by
    induction q using PolynomialModule.induction_linear with
    | zero => simp only [map_zero]; exact continuousAt_const
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | single n x =>
      simp only [PolynomialModule.eval_single, map_smul, smul_eq_mul]
      exact ((Complex.continuous_ofReal.continuousAt.comp hr).pow n).mul continuousAt_const
  simpa only [hp] using h p

end ClassicalFPP.SectionThree
