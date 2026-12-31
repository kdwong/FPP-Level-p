import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenPlaneFactors

/-! Two oriented isotropic bases on the exchanged real planes.
The indices are e+, e−, f+, f−, in that order. -/
noncomputable section
open Module Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
def E (i j : Fin 4) : Mat := Matrix.single i j 1
def h₁ : Mat := E 0 0 - E 1 1
def h₂ : Mat := E 2 2 - E 3 3
def X : Mat := E 0 3 - E 2 1
def Y : Mat := E 3 0 - E 1 2
def U : Mat := E 0 2 - E 3 1
def V : Mat := E 2 0 - E 1 3
def P : Mat := E 1 3 + E 2 0
def Q : Mat := E 2 3 + E 2 3
def M : Mat := E 0 0 + E 1 1 - (E 2 2 + E 3 3)
def N : Mat := E 0 3 + E 2 1
def R : Mat := E 0 2 + E 3 1
def Z : Mat := E 0 1 + E 0 1

private theorem prod (i j p q : Fin 4) :
    E i j * E p q = if j = p then E i q else 0 := by
  unfold E
  split
  · subst p
    rw [single_mul_single_same,one_mul]
  next h => exact single_mul_single_of_ne _ _ _ _ h _

local macro "block_rel" : tactic =>
  `(tactic| (simp [Ring.lie_def, X,Y,U,V,h₁,h₂,P,Q,M,N,R,Z,
    sub_mul,mul_sub,add_mul,mul_add,prod] <;> abel))

theorem brXY : ⁅X,Y⁆ = h₁ + h₂ := by block_rel
theorem brUV : ⁅U,V⁆ = h₁ - h₂ := by block_rel
theorem brXU : ⁅X,U⁆ = 0 := by block_rel
theorem brXV : ⁅X,V⁆ = 0 := by block_rel
theorem brUY : ⁅U,Y⁆ = 0 := by block_rel
theorem brYV : ⁅Y,V⁆ = 0 := by block_rel
theorem brXP : ⁅X,P⁆ = -Q := by block_rel
theorem brXQ : ⁅X,Q⁆ = 0 := by block_rel
theorem brXM : ⁅X,M⁆ = -(N + N) := by block_rel
theorem brXN : ⁅X,N⁆ = 0 := by block_rel
theorem brXR : ⁅X,R⁆ = Z := by block_rel
theorem brXZ : ⁅X,Z⁆ = 0 := by block_rel
theorem brUP : ⁅U,P⁆ = M := by block_rel
theorem brUQ : ⁅U,Q⁆ = N + N := by block_rel
theorem brUM : ⁅U,M⁆ = -(R + R) := by block_rel
theorem brUN : ⁅U,N⁆ = Z := by block_rel
theorem brUR : ⁅U,R⁆ = 0 := by block_rel
theorem brUZ : ⁅U,Z⁆ = 0 := by block_rel

theorem br1X : ⁅h₁,X⁆ = (1 : ℂ) • X := by
  block_rel
theorem br1Y : ⁅h₁,Y⁆ = (-1 : ℂ) • Y := by
  block_rel
theorem br1U : ⁅h₁,U⁆ = (1 : ℂ) • U := by
  block_rel
theorem br1V : ⁅h₁,V⁆ = (-1 : ℂ) • V := by
  block_rel
theorem br1P : ⁅h₁,P⁆ = (-1 : ℂ) • P := by
  block_rel
theorem br1Q : ⁅h₁,Q⁆ = (0 : ℂ) • Q := by
  block_rel
theorem br1M : ⁅h₁,M⁆ = (0 : ℂ) • M := by
  block_rel
theorem br1N : ⁅h₁,N⁆ = (1 : ℂ) • N := by
  block_rel
theorem br1R : ⁅h₁,R⁆ = (1 : ℂ) • R := by
  block_rel
theorem br1Z : ⁅h₁,Z⁆ = (2 : ℂ) • Z := by
  rw [two_smul]; block_rel
theorem br2X : ⁅h₂,X⁆ = (1 : ℂ) • X := by
  block_rel
theorem br2Y : ⁅h₂,Y⁆ = (-1 : ℂ) • Y := by
  block_rel
theorem br2U : ⁅h₂,U⁆ = (-1 : ℂ) • U := by
  block_rel
theorem br2V : ⁅h₂,V⁆ = (1 : ℂ) • V := by
  block_rel
theorem br2P : ⁅h₂,P⁆ = (1 : ℂ) • P := by
  block_rel
theorem br2Q : ⁅h₂,Q⁆ = (2 : ℂ) • Q := by
  rw [two_smul]; block_rel
theorem br2M : ⁅h₂,M⁆ = (0 : ℂ) • M := by
  block_rel
theorem br2N : ⁅h₂,N⁆ = (1 : ℂ) • N := by
  block_rel
theorem br2R : ⁅h₂,R⁆ = (-1 : ℂ) • R := by
  block_rel
theorem br2Z : ⁅h₂,Z⁆ = (0 : ℂ) • Z := by
  block_rel

#print axioms brUP
end ClassicalFPP.SectionSeven.PlaneExchange
