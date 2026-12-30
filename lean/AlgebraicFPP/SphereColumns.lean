import AlgebraicFPP.SphereFactors
import Mathlib.Tactic.Module

/-! The three coefficients for a spherical or spinorial rank one calculation. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

/-- The constant a is zero for the trivial coefficient, and
(d-1)/4 for the spin coefficient of the transverse rotations. -/
def offset (d a : ℂ) := (d-1)^2 + 4*a - 2*d*a

structure Column where
  p : ℂ
  q : ℂ
  r : ℂ

namespace Column

def start (d t : ℂ) : Column := ⟨(t+d)/2, 1, 0⟩

def step (d a c : ℂ) (u : Column) : Column :=
  ⟨d*u.p + (2*c-d*a)*u.q - d*a*u.r,
    2*u.p + (2-d)*u.q - 2*a*u.r, -2*u.q⟩

def row (d a c t : ℂ) : ℕ → Column
  | 0 => start d t
  | n+1 => step d a c (row d a c t n)

variable (d a c t : ℂ)

/-- The characteristic polynomial of the three coefficient relations
is X times the quadratic for the two shifted Casimir eigenvalues. -/
theorem cubic_step (x : Column) :
    let y := step d a c x
    let z := step d a c y
    let w := step d a c z
    let b := 1-(4*c + offset d a)
    (w.p - 2*z.p + b*y.p = 0) ∧ (w.q - 2*z.q + b*y.q = 0) ∧
      (w.r - 2*z.r + b*y.r = 0) := by
  dsimp only [step,offset]
  constructor
  · ring
  constructor <;> ring

theorem cubic_row (n : ℕ) :
    let y := row d a c t (n+1)
    let z := row d a c t (n+2)
    let w := row d a c t (n+3)
    let b := 1-(4*c + offset d a)
    (w.p - 2*z.p + b*y.p = 0) ∧ (w.q - 2*z.q + b*y.q = 0) ∧
      (w.r - 2*z.r + b*y.r = 0) :=
  cubic_step d a c (row d a c t n)

/-- Interpolation changes the signs of the half sum and of the
transverse equations. The term with the spin action cancels. -/
theorem quadratic_row :
    let x := row d a c t 0
    let y := row d a c t 1
    let z := row d a c t 2
    let Δ := discriminant (offset d a) t c
    (Δ*x.p + 2*z.p - 2*(t+2)*y.p = Δ*((t-d)/2)) ∧
    (Δ*x.q + 2*z.q - 2*(t+2)*y.q = -Δ) ∧
    (Δ*x.r + 2*z.r - 2*(t+2)*y.r = 0) := by
  dsimp only [row,start,step,offset,discriminant]
  constructor
  · ring
  constructor <;> ring

end Column

variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem two_terms (u v : W) (p q r s x y a b c : ℂ) :
    a • (p • u + q • v) + b • (r • u + s • v) - c • (x • u + y • v) =
      (a*p+b*r-c*x) • u + (a*q+b*s-c*y) • v := by module

theorem two_terms_cubic (u v : W) (p q r s x y b : ℂ)
    (h₁ : p - 2*r + b*x = 0) (h₂ : q - 2*s + b*y = 0) :
    (p • u + q • v) - (2 : ℂ) • (r • u + s • v) + b • (x • u + y • v) = 0 := by
  calc
    _ = (p-2*r+b*x) • u + (q-2*s+b*y) • v := by module
    _ = 0 := by rw [h₁,h₂,zero_smul,zero_smul,zero_add]

end ClassicalFPP.OrdinaryInduction.Angular.Sphere
