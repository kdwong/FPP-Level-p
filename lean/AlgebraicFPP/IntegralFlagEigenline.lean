import SharedGK.Modules.Basic
import AlgebraicFPP.SpinInfinitesimalAgreement
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Action of a lifted real one-parameter subgroup on an eigenvector. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
  Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2600
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule Variation

variable {A V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)
  {D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
  {Z : AlgebraicGroupLieAlgebra ℝ A}

theorem RealLift.on_eigenline (h : RealLift D Z) (z : ℂ) (v : V)
    (hv : infinitesimal c D v = z • v) (t : ℝ) :
    realOrbit c Z t v = Complex.exp (t*z) • v := by
  let G := fun s : ℝ ↦ Complex.exp (s*z) • (1 : End ℂ ℂ)
  let f := (LinearMap.id (R := ℂ) (M := ℂ)).smulRight v
  have hf (x : ℂ) : Derivative (fun s ↦ f (G s x)) (infinitesimal c D (f x)) := by
    intro l
    change HasDerivAt (fun s : ℝ ↦ l ((Complex.exp (s*z) * x) • v))
      (l (infinitesimal c D (x • v))) 0
    simp only [map_smul,hv,smul_eq_mul]
    have hd := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const z).cexp.mul_const x).mul_const (l v)
    simpa [mul_comm,mul_left_comm,mul_assoc] using hd
  have hg : G 0 = 1 := by simp [G]
  have hadd (a b : ℝ) : G (a+b) = G a * G b := by
    apply LinearMap.ext
    intro x
    change Complex.exp (↑(a+b)*z) * x = Complex.exp (a*z) * (Complex.exp (b*z) * x)
    rw [Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]
  have hr := intertwines_real_groups (realOrbit c Z) G (infinitesimal c D) f
    (realOrbit_zero c Z) hg (h.realOrbit_add c) hadd (h.realOrbit_derivative c) hf t 1
  simpa [G,f] using hr.symm

#print axioms RealLift.on_eigenline
end ClassicalFPP.CompactFactor
