import ClassicalFPP.SectionSevenContinuation
import ClassicalFPP.SectionSevenEnd
import ClassicalFPP.SpinEndTransition
import ClassicalFPP.SectionThreeCircle

/-! Projected intertwining relations for the circle and both spin ends.
The target embedding includes the sign of the noncompact generator
under the reflection. -/

noncomputable section
open ClassicalFPP.SpinClifford ClassicalFPP.SectionThree
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP.SectionSeven.LocalOperator

variable (D : LocalOperator)

/-- Intertwining on a projected noncompact derivative of a vector
on the normalized source type. -/
def Compares (φ : ℂ → D.F) : Prop :=
  ∀ t : ℝ, 0 < t → D.A t (D.i (φ t)) = -D.j (φ (-t))

theorem Compares.transition {D : LocalOperator} {φ : ℂ → D.F} (h : D.Compares φ)
    (κ : ℝ) {v : D.F} (hv : v ≠ 0) (he : ∀ z : ℂ, φ z = (z + κ) • v) :
    D.Transition κ := by
  refine ⟨v, hv, fun s hs ↦ ?_⟩
  have eq := h s hs
  rw [he, he, show -(s : ℂ) + κ = -(s - (κ : ℂ)) by ring,
    neg_smul, map_neg, neg_neg] at eq
  simpa only [Complex.ofReal_add, Complex.ofReal_sub] using eq

/-- A comparison for the raising vector on an oriented exchange
circle. The reflected circle treats negative target weights. -/
def Circle (n : ℤ) : Prop :=
  ∃ v : D.F, v ≠ 0 ∧
    D.Compares (fun z ↦ circleRaisingOperator z (circleWeight n) 0 • v)

theorem Circle.transition {D : LocalOperator} {n : ℤ} (h : D.Circle n) :
    D.Transition ((n : ℝ) + 1) := by
  obtain ⟨v, hv, hc⟩ := h
  apply hc.transition _ (smul_ne_zero (show (1 / 2 : ℂ) ≠ 0 by norm_num) hv)
  intro z
  rw [circle_raising_weight, smul_smul]
  simp only [circleWeight, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_intCast]
  congr 1
  ring

/-- The inducing projection at a minimal end. The compact fibre is
the half-spin of the opposite chirality. -/
structure LineEnd where
  I : Type
  [finiteI : Fintype I]
  [orderI : LinearOrder I]
  X : Type
  [addX : AddCommGroup X]
  [spaceX : Module ℂ X]
  F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X
  even : Even (Fintype.card I)
  ε : ℂ
  i : I
  φ : chirality F (-ε) →ₗ[ℂ] D.F
  nonzero : φ ≠ 0
  intertwines : ∀ u, D.Compares (fun z ↦ endTransition F even ε i φ z u)

attribute [instance] LineEnd.finiteI LineEnd.orderI LineEnd.addX LineEnd.spaceX

theorem LineEnd.transition {D : LocalOperator} (E : D.LineEnd) : D.Transition 0 := by
  have hn := endTransition_ne_zero E.F E.even E.ε E.i E.φ E.nonzero (x := 1) one_ne_zero
  obtain ⟨u, hu⟩ : ∃ u, endTransition E.F E.even E.ε E.i E.φ 1 u ≠ 0 := by
    by_contra! hz
    exact hn (LinearMap.ext hz)
  apply (E.intertwines u).transition _ hu
  intro z
  simp only [endTransition_eq, one_smul, LinearMap.smul_apply, Complex.ofReal_zero,
    add_zero]

/-- The two-plane end. The space X carries odd spin. The same
orientation is used for both operators in the comparison. -/
structure PlaneEnd (k : ℕ) where
  I : Type
  [finiteI : Fintype I]
  X : Type
  [addX : AddCommGroup X]
  [spaceX : Module ℂ X]
  [nontrivialX : Nontrivial X]
  F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X
  i : I
  j : I
  distinct : i ≠ j
  θ : ℂ
  square : θ * θ = -1
  T : Mat₂ →ₗ[ℂ] Module.End ℂ X
  R : Finset I
  b : ℕ
  axes : R.card + 1 = 2 * b
  a : X →ₗ[ℂ] D.F
  embedding : Function.Injective a
  intertwines : ∀ s, isotropic F i j θ s = 0 →
    D.Compares (fun z ↦ a (endAction F i j θ T k z R s))

attribute [instance] PlaneEnd.finiteI PlaneEnd.addX PlaneEnd.spaceX PlaneEnd.nontrivialX

theorem PlaneEnd.transition {D : LocalOperator} {k : ℕ} (E : D.PlaneEnd k) :
    D.Transition ((k : ℝ) / 2) := by
  obtain ⟨s, hs, hz⟩ := isotropic_exists E.F E.distinct E.square
  have hn : E.a (isotropic E.F E.i E.j (-E.θ) s) ≠ 0 :=
    fun he ↦ isotropic_ne E.F hs hz (E.embedding (he.trans (map_zero E.a).symm))
  apply (E.intertwines s hz).transition _ hn
  intro z
  rw [endAction_eq E.F E.T E.distinct E.square hz k z E.R E.axes, map_smul]
  simp

end ClassicalFPP.SectionSeven.LocalOperator
