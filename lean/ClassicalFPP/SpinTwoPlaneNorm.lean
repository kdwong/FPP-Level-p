import ClassicalFPP.SpinHighestNormExcess
import ClassicalFPP.SpinHighestAbsolutePlaneBound

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Module Representation RealCoveringGroup
open Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped BigOperators Matrix.Norms.Operator

namespace ClassicalFPP.SpinClifford

attribute [local instance] LieRing.ofAssociativeRing
  canonicalComplexRealModule canonicalComplexScalarTower

variable {n : ℕ} {L V : Type*} [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L] [ConnectedSpace L]
  [TopologicalSpace (CliffordAlgebra (realForm (Fin (n + 1))))]
  [IsModuleTopology ℝ (CliffordAlgebra (realForm (Fin (n + 1))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  [AddCommGroup V] [Module ℂ V]
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V) [IsIrreducible ρ]
  (hρ : IsCompactSpinSmooth C hp hV ρ)
  (E : L ≃ₜ* compactSpin (Fin (n + 1)))
  (hz : (E C.z : CliffordAlgebra (realForm (Fin (n + 1)))) = -1)
  (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (realForm (Fin (n + 1))) (E g) : Module.End ℝ (Fin (n + 1) → ℝ)))
  (hg : C.IsGenuine ρ)
  (Ξ : TypeBRightCompactRowCoordinates C hp) (weight : Fin ((n + 1) / 2) → ℂ)
  (H : HasCompactSpinHighestWeight C hp hV ρ hρ Ξ weight)

include hz hx hg H

local notation "r" => ((n + 1) / 2)

/-- The full two-plane norm estimate from the original compact action and a nonzero inducing-fibre map. -/
theorem genuine_twoPlane_norm_of_inducing_spectrum
    (hodd : Odd (n + 1)) (hr : 1 ≤ r)
    (k : ℕ) (hk : 2 ≤ k) (hkr : k ≤ 2 * r + 1) (t : ℝ)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : Module.End ℂ W) (φ : V →ₗ[ℂ] W) (hφ : φ ≠ 0)
    (he : ∀ v, D (φ v) = φ (compactPlaneWeightOperator C hp hV ρ hρ (Ξ.e ⟨0, hr⟩) v) +
      (t : ℂ) • φ v)
    (hlower : ∀ u, D.HasEigenvalue u → (k : ℝ) ≤ |u.re|) :
    (∑ i : Fin r, (1 / 2 + twiceCompactRho true i) ^ 2) + ((k : ℝ) - 1 / 2) ^ 2 ≤
      (∑ i : Fin r, ((weight i).re + twiceCompactRho true i) ^ 2) + t ^ 2 := by
  have hn : 2 ≤ n := by
    obtain ⟨s, hs⟩ := hodd
    omega
  exact genuine_twoPlane_norm_of_circle_weight C hp hV ρ hρ E hz hx hg Ξ weight H hodd hr k hk hkr t
    (compact_circle_abs_weight_inequality_of_intertwiner C hp hV ρ hρ Ξ weight H hn hr D φ hφ t k he hlower)

end ClassicalFPP.SpinClifford
