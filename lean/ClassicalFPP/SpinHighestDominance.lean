import ClassicalFPP.SpinGenuineWeights
import ClassicalFPP.OrthogonalHighestDominance

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxErrors 12
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Module Representation RealCoveringGroup
open Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct BigOperators Matrix.Norms.Operator

namespace ClassicalFPP.SpinClifford

attribute [local instance] LieRing.ofAssociativeRing
  canonicalComplexRealModule canonicalComplexScalarTower

variable {n : ℕ} {L V : Type*} [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

local notation "𝔰𝔬" => ↥(LieAlgebra.Orthogonal.so (Fin (n + 1)) ℝ).toSubmodule
local notation "Iₖ" => 𝓘(ℝ, 𝔰𝔬)

variable [AddCommGroup V] [Module ℂ V]
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V)
  (hρ : IsCompactSpinSmooth C hp hV ρ)
  (Ξ : TypeBRightCompactRowCoordinates C hp) (weight : Fin ((n + 1) / 2) → ℂ)
  (H : HasCompactSpinHighestWeight C hp hV ρ hρ Ξ weight)

include H

/-- The original highest vector gives both long-root dominance inequalities. -/
theorem compact_highestWeight_long_dominance (i j : Fin ((n + 1) / 2)) (hij : i < j) :
    (weight j).re ≤ (weight i).re ∧ -(weight j).re ≤ (weight i).re := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp Ξ.d.symm.toLieHom
  letI : Module.Finite ℂ V := hV
  obtain ⟨v, hv, hw, hk⟩ := H
  exact ClassicalFPP.paired_highestWeight_re_dominant Ξ.opp Ξ.ho Ξ.p Ξ.h Ξ.hneg Ξ.hpos Ξ.hanti d
    weight v hv (fun k ↦ hw k) (fun x y hxy ↦ hk x y hxy) i j hij

/-- In odd orthogonal dimension, the short-root inequalities also follow from the original highest vector. -/
theorem compact_highestWeight_short_nonneg (hodd : Odd (n + 1)) (i : Fin ((n + 1) / 2)) :
    0 ≤ (weight i).re := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp Ξ.d.symm.toLieHom
  letI : Module.Finite ℂ V := hV
  obtain ⟨v, hv, hw, hk⟩ := H
  obtain ⟨z, hz⟩ := ClassicalFPP.involution_exists_fixed_of_odd_card Ξ.opp Ξ.ho (by simpa using hodd)
  exact ClassicalFPP.paired_highestWeight_re_nonneg_of_fixed Ξ.opp Ξ.ho Ξ.p Ξ.h Ξ.hneg Ξ.hpos d
    z hz weight v hv (fun k ↦ hw k) (fun x y hxy ↦ hk x y hxy) i

variable [TopologicalSpace (CliffordAlgebra (realForm (Fin (n + 1))))]
  [IsModuleTopology ℝ (CliffordAlgebra (realForm (Fin (n + 1))))]
  (E : L ≃ₜ* compactSpin (Fin (n + 1)))
  (hz : (E C.z : CliffordAlgebra (realForm (Fin (n + 1)))) = -1)
  (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (realForm (Fin (n + 1))) (E g) : Module.End ℝ (Fin (n + 1) → ℝ)))
  (hg : C.IsGenuine ρ)

include hz hx hg

/-- The genuine type D shifted-norm bound on the original representation, with dominance derived. -/
theorem genuine_typeD_norm_lower_bound (_he : Even (n + 1)) :
    ∑ i : Fin ((n + 1) / 2), (1 / 2 + twiceCompactRho false i) ^ 2 ≤
      ∑ i : Fin ((n + 1) / 2), ((weight i).re + twiceCompactRho false i) ^ 2 :=
  genuine_typeD_highestWeight_norm_minimum C hp hV ρ hρ E hz hx hg Ξ weight H
    (compact_highestWeight_long_dominance C hp hV ρ hρ Ξ weight H)

/-- The genuine type B shifted-norm bound on the original representation, with dominance derived. -/
theorem genuine_typeB_norm_lower_bound (hodd : Odd (n + 1)) :
    ∑ i : Fin ((n + 1) / 2), (1 / 2 + twiceCompactRho true i) ^ 2 ≤
      ∑ i : Fin ((n + 1) / 2), ((weight i).re + twiceCompactRho true i) ^ 2 :=
  genuine_typeB_highestWeight_norm_minimum C hp hV ρ hρ E hz hx hg Ξ weight H
    (compact_highestWeight_short_nonneg C hp hV ρ hρ Ξ weight H hodd)

end ClassicalFPP.SpinClifford
