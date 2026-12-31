import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalTurnAction
import AlgebraicFPP.PrincipalSmallFactors
import AlgebraicFPP.DualPlaneSpectrum

/-! The two generators belonging to one pair of axes have the same
conjugation sign. Their product thus commutes with the full stabilizer. -/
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
variable {n c : ℕ}




variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
  (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W) (z w : ℂ)

local notation "T" => pairGenerator (firstGenerator (rowGenerator F z)) (secondGenerator (rowGenerator G w))
local notation "R" => (firstRow c F z).tprod (secondRow n G w)


theorem paired_turn_invariant (e : Fin c ↪ Fin n)
    (U : End ℂ (spinRow F z ⊗[ℂ] spinRow G w))
    (hu : ∀ {i j : Fin c} (h : i ≠ j), Commute (T (leftPair e h) * T (rightPair n h)) U)
    (s : Signs c) :
    Commute ((preserves_spinRow F e z).diagonalAction
      (preserves_spinRow G (Function.Embedding.refl _) w) s) U := by
  have ha : R (pairedSigns e s) = (preserves_spinRow F e z).diagonalAction
      (preserves_spinRow G (Function.Embedding.refl _) w) s := by
    rw [Representation.tprod_apply]
    change TensorProduct.map (compactRow F z (signLift e s))
      (compactRow G w (signLift (Function.Embedding.refl _) s)) = _
    rw [compact_sign_action,compact_sign_action]
    rfl
  rw [← ha]
  refine paired_turn_induction e (fun g ↦ Commute (R g) U) ?_ ?_ s
  · rw [map_one]
    exact Commute.one_left _
  intro i j h g hg
  rw [map_mul,paired_half_turn]
  exact Commute.mul_left ((hu h).smul_left (4 : ℂ)) hg

theorem paired_invariance {W' X : Type} [AddCommGroup W'] [Module ℂ W']
    [AddCommGroup X] [Module ℂ X]
    (T₁ T₂ : End ℂ W') (Y₁ Y₂ U : End ℂ X) (r : ℂ)
    (e : W' ≃ₗ[ℂ] Dual ℂ X)
    (h₁ : ∀ x, e (T₁ x) = (-Y₁.dualMap) (e x))
    (h₂ : ∀ x, e (T₂ x) = (-Y₂.dualMap) (e x))
    (hr : r*r=1)
    (hu : ∀ x, U (Y₁ x) = r • Y₁ (U x))
    (hv : ∀ x, U (Y₂ x) = r • Y₂ (U x)) :
    Commute (T₁*T₂) (e.symm.conj U.dualMap) := by
  apply LinearMap.ext
  intro v
  apply e.injective
  change e (T₁ (T₂ (e.symm (U.dualMap (e v))))) =
    e (e.symm (U.dualMap (e (T₁ (T₂ v)))))
  rw [e.apply_symm_apply,h₁,h₂,e.apply_symm_apply,h₁,h₂]
  apply LinearMap.ext
  intro x
  change - -e v (U (Y₂ (Y₁ x))) = - -e v (Y₂ (Y₁ (U x)))
  rw [hv,hu,map_smul Y₂,smul_smul,hr,one_smul]

#print axioms paired_turn_invariant
#print axioms paired_invariance
end ClassicalFPP.SectionSeven.Axes
