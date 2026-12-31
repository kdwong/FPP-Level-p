import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCubicPoint
import AlgebraicFPP.SpinRealFrame

/-! Action of the one-parameter subgroups on pairs of rows. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PlaneRotation
open RationalComodule Matrix WithConv
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V]

open SectionSeven.Axes
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def axis (i j : I) : End ℂ (I → ℂ) := Matrix.toLin' (Complex.I • skewUnit i j)

theorem axis_val (i j : I) (x : I → ℂ) :
    axis i j x = Complex.I • (Pi.single i (x j) - Pi.single j (x i)) := by
  simp [axis,skewUnit,single_mulVec]
  rfl

theorem axis_cubic (i j : I) (hne : i ≠ j) (x : I → ℂ) :
    axis i j (axis i j (axis i j x)) = axis i j x := by
  simp only [axis_val]
  funext k
  by_cases h : k = i
  · simp [h,hne,hne.symm,←mul_assoc,Complex.I_mul_I]
  by_cases h' : k = j
  · simp [h',hne,hne.symm,←mul_assoc,Complex.I_mul_I]
  simp [Pi.single_apply,h,h']

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A] [TauCeti.Comodule ℂ A V]
local notation "G" => WithConv (A →ₐ[ℂ] ℂ)

theorem rotates (e : (I → ℂ) ≃ₗ[ℂ] V)
    (hi : Function.Injective (lieAction (B := A) V))
    (P : (G) →* (M))
    (hp : ∀ p x, atPoint p.ofConv inferInstance (e x) = e (P p *ᵥ x))
    {i j : I} (hne : i ≠ j)
    (D : AlgebraicGroupLieAlgebra ℂ A) (hd : ∀ x, lieAction V D (e x) = e (axis i j x))
    (a b : ℂ) (hr : a ^ 2 + b ^ 2 = 1) :
    ∃ p : G, ∀ X, Rotate X (P p * X) i j a b := by
  have hc (v : V) : lieAction V D (lieAction V D (lieAction V D v)) = lieAction V D v := by
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [hd,hd,hd,axis_cubic _ _ hne]
  obtain ⟨p,h⟩ := cubic_point hi D (lieAction V D) rfl hc a b hr
  refine ⟨toConv p,fun X ↦ ?_⟩
  have H (t : I) : (P (toConv p) * X).col t = X.col t +
      (-Complex.I*b) • axis i j (X.col t) +
      (a-1) • axis i j (axis i j (X.col t)) := by
    rw [show (P (toConv p) * X).col t = P (toConv p) *ᵥ X.col t from rfl]
    apply e.injective
    rw [←hp,h,hd,hd,map_add,map_add,map_smul,map_smul]
  have H' (t k : I) := congrFun (H t) k
  simp only [axis_val,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Matrix.col_apply] at H'
  refine ⟨fun t ↦ ?_,fun t ↦ ?_,fun k h₁ h₂ t ↦ ?_⟩
  · rw [H']
    simp [hne,hne.symm]
    linear_combination -(a-1) * X i t * Complex.I_sq - b * X j t * Complex.I_sq
  · rw [H']
    simp [hne,hne.symm]
    linear_combination -(a-1) * X j t * Complex.I_sq + b * X i t * Complex.I_sq
  · simpa [Pi.single_apply,h₁,h₂] using H' t k

#print axioms rotates
end ClassicalFPP.OrdinaryGrading.PlaneRotation
