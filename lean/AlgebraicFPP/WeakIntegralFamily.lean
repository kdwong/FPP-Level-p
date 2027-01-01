import SharedGK.Modules.Basic
import AlgebraicFPP.WeakIntegralContinuation

/-! The weak integral in a fixed compact realization of normalized induction.
The point of specialization is zero on a complex line chosen through the given
parameter. The auxiliary point lies in the domain of absolute convergence. -/

noncomputable section
open Module Filter MeasureTheory
open scoped Topology Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000

namespace ClassicalFPP.OrdinaryInduction.WeakIntegral

variable {K N : Type} [MeasurableSpace N]
    {X Y V X' Y' V' : Type}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y']
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- In the compact realization, `input z n k` evaluates a section at
the product of the integration variable with a compact point. The target
is tested by a separating family of linear forms, so no completion of the
algebraic coefficient space is required. -/
structure Family (K : Type) (μ : Measure N) (a : ℂ)
    (X Y V : Type) [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup V] [Module ℂ V] where
  input : ℂ → N → K → X →ₗ[ℂ] V
  output : K → Y →ₗ[ℂ] V
  tests : Set (Dual ℂ V)
  separate : ∀ y y' : Y, (∀ k, ∀ l ∈ tests, l (output k y) = l (output k y')) → y = y'
  op : ℂ → X →ₗ[ℂ] Y
  scalar : ℂ → ℂ
  nonzero : ∀ᶠ z in 𝓝 a, scalar z ≠ 0
  formula : ∀ x k, ∀ l ∈ tests, ∀ᶠ z in 𝓝 a,
    Integrable (fun n ↦ l (input z n k x)) μ ∧
    scalar z * l (output k (op z x)) = ∫ n, l (input z n k x) ∂μ
  meromorphic : ∀ x k, ∀ l ∈ tests, Meromorphic (fun z ↦ l (output k (op z x)))
  regular : ∀ x k, ∀ l ∈ tests, ContinuousAt (fun z ↦ l (output k (op z x))) 0

variable {μ : Measure N} {a : ℂ}
  (S : Family K μ a X Y V) (T : Family K μ a X' Y' V')
  (i : V →ₗ[ℂ] V') (j : X →ₗ[ℂ] X') (j' : Y →ₗ[ℂ] Y')

/-- The two induced maps are defined pointwise by the same map of
inducing spaces. No relation between intertwining operators is assumed. -/
structure Pointwise : Prop where
  before : ∀ z n k x, T.input z n k (j x) = i (S.input z n k x)
  after : ∀ k y, T.output k (j' y) = i (S.output k y)
  test : ∀ l ∈ T.tests, l.comp i ∈ S.tests

variable {S T i j j'} (e : Pointwise S T i j j')

include e

theorem Pointwise.integral (x : X) (k : K) {l : Dual ℂ V'} (hl : l ∈ T.tests) :
    ∀ᶠ z in 𝓝 a, T.scalar z * l (T.output k (T.op z (j x))) =
      S.scalar z * l (T.output k (j' (S.op z x))) := by
  filter_upwards [T.formula (j x) k l hl, S.formula x k _ (e.test l hl)] with z ht hs
  rw [e.after]
  exact equal_integrals ht.2 hs.2 (fun n ↦ congrArg l (e.before z n k x))

/-- A common nonzero coefficient on a fixed copy of a compact type
determines the scalar even if other compact types have higher multiplicity. -/
theorem Pointwise.scalar (x : X) (k : K) {l : Dual ℂ V'} (hl : l ∈ T.tests)
    (h : ∀ᶠ z in 𝓝 a, l (T.output k (T.op z (j x))) =
      l (T.output k (j' (S.op z x))) ∧ l (T.output k (j' (S.op z x))) ≠ 0) :
    T.scalar =ᶠ[𝓝 a] S.scalar := by
  filter_upwards [e.integral x k hl,h] with z hz he
  rw [he.1] at hz
  exact mul_right_cancel₀ he.2 hz

/-- Equality at every regular specialization, including a point on a
wall of the original parabolic. -/
theorem Pointwise.specialize (hs : T.scalar =ᶠ[𝓝 a] S.scalar) (x : X) :
    T.op 0 (j x) = j' (S.op 0 x) := by
  apply T.separate
  intro k l hl
  rw [e.after]
  refine at_regular (a := a) (b := 0) (T.meromorphic (j x) k l hl)
    (S.meromorphic x k _ (e.test l hl)) ?_
    (T.regular (j x) k l hl) (S.regular x k _ (e.test l hl))
  filter_upwards [e.integral x k hl,hs,T.nonzero] with z hz he hn
  rw [← he,e.after] at hz
  exact mul_left_cancel₀ hn hz

#print axioms Pointwise.integral
#print axioms Pointwise.scalar
#print axioms Pointwise.specialize

end ClassicalFPP.OrdinaryInduction.WeakIntegral
