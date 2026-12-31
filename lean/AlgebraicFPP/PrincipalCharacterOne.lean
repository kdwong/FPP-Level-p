import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalSimultaneous

/-! Application of the Clifford calculation to an arbitrary irreducible
constituent on the compact part of the maximally split Cartan subgroup. -/
set_option Elab.async false
noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford

open Langlands.LinearAlgebraicGroups CompactFactor RationalComodule
variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  {c d : ℕ}
  (D : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)
  (F : CliffordAlgebra (form (Fin (c+d))) →ₐ[ℂ] End ℂ (standardSpace (Fin (c+d))))
  (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ (standardSpace (Fin c)))
  (z w : ℂ)
private local instance (n : ℕ) : Module.Finite ℂ (standardSpace (Fin n)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin n) / 2))).ExteriorAlgebra

local notation "T" => pairGenerator (firstGenerator (rowGenerator F z)) (secondGenerator (rowGenerator G w))
local notation "e₀" => firstAxes c d

theorem on_paired_axes (hc : 0 < c) (hd : d ≤ 1) (hz : z*z = 1) (hw : w*w = 1)
    (ht : DualPlaneType (W := spinRow F z ⊗[ℂ] spinRow G w) D a ((firstRow c F z).tprod (secondRow (c+d) G w)))
    {I : Type} (R : I → End ℂ V) (S : I → End ℂ W)
    (hS : ∀ M : Submodule ℂ W, (∀ i x, x ∈ M → S i x ∈ M) → M = ⊥ ∨ M = ⊤)
    (e : W →ₗ[ℂ] V) (hne : e ≠ 0) (he : ∀ i x, e (S i x) = R i (e x))
    (hR : ∀ k {i j : Fin c} (h : i ≠ j), ∃ r : ℂ, r*r = 1 ∧
        (∀ x, R k (infinitesimal a (D (leftPair (e₀) h)) x) =
          r • infinitesimal a (D (leftPair (e₀) h)) (R k x)) ∧
        (∀ x, R k (infinitesimal a (D (rightPair (c+d) h)) x) =
          r • infinitesimal a (D (rightPair (c+d) h)) (R k x))) :
    finrank ℂ W = 1 := by
  obtain ⟨u,hu⟩ := ht.differential (derivative_spin_rows F G z w)
  refine AxisSpin.character_of_restriction R S hS e hne he (line_signs hc hd F G z w hz hw) u ?_
  intro k s
  refine paired_turn_invariant F G z w (e₀) _ ?_ s
  intro i j h
  obtain ⟨r,hr,hl,ht'⟩ := hR k h
  exact paired_invariance (W' := spinRow F z ⊗[ℂ] spinRow G w) (X := V)
    (T (leftPair (e₀) h)) (T (rightPair (c+d) h))
    (infinitesimal a (D (leftPair (e₀) h))) (infinitesimal a (D (rightPair (c+d) h)))
    (R k) r u (hu (leftPair (e₀) h)) (hu (rightPair (c+d) h)) hr hl ht'

#print axioms on_paired_axes
end ClassicalFPP.SectionSeven.Axes
