import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagExponential

/-! A simultaneous lift for the two defining rows. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
  Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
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


variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W) (K : ABPTV.CompactRealization A)
local notation "ρ" => (pointRepresentation c).comp K.complexPoints
local notation "σ" => (pointRepresentation d).comp K.complexPoints

theorem rotate_rows
    (hr : (CoordinateConjugation.complexification A).tangent D = D)
    {a b : ℝ} (hab : a^2 + b^2 = 1) :
    ∃ k : K.K,
      (∀ u v, infinitesimal c D u = -v → infinitesimal c D v = u →
        (ρ) k u = (a:ℂ) • u - (b:ℂ) • v ∧
        (ρ) k v = (b:ℂ) • u + (a:ℂ) • v) ∧
      (∀ v, infinitesimal c D v = 0 → (ρ) k v = v) ∧
      (∀ w, infinitesimal d D w = 0 → (σ) k w = w) := by
  have he (x : A) : ∃ r : ℝ, realEvaluation x D = (r : ℂ) := by
    have hx := realEvaluation_conj x D
    rw [hr] at hx
    exact ⟨(realEvaluation x D).re,(Complex.conj_eq_iff_re.mp hx.symm).symm⟩
  obtain ⟨Z,hZ⟩ := ClassicalLinearRealGroup.real_tangent D he
  change RealLift D Z at hZ
  obtain ⟨t,hp,hm⟩ := plane_time hab
  obtain ⟨k,hk⟩ := K.point_onto (exponentialPoint Z t)
  have h₁ : (ρ) k = realOrbit c Z t := by
    change pointRepresentation c (complexPointHom A (K.point k)) = _
    rw [hk]; rfl
  have h₂ : (σ) k = realOrbit d Z t := by
    change pointRepresentation d (complexPointHom A (K.point k)) = _
    rw [hk]; rfl
  refine ⟨k,?_,?_,?_⟩
  · rw [h₁]
    exact hZ.on_pair c hp hm
  · intro v hv
    rw [h₁,hZ.on_eigenline c 0 v (by rw [hv,zero_smul]),mul_zero,Complex.exp_zero,one_smul]
  · intro w hw
    rw [h₂,hZ.on_eigenline d 0 w (by rw [hw,zero_smul]),mul_zero,Complex.exp_zero,one_smul]

#print axioms rotate_rows
end ClassicalFPP.CompactFactor
