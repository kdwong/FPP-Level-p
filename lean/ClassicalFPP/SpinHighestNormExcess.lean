import ClassicalFPP.SpinHighestDominance
import ClassicalFPP.SpinNormExcess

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
  [IsTopologicalGroup L] [T2Space L]
  [TopologicalSpace (CliffordAlgebra (realForm (Fin (n + 1))))]
  [IsModuleTopology ℝ (CliffordAlgebra (realForm (Fin (n + 1))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  [AddCommGroup V] [Module ℂ V]
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V)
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

theorem genuine_typeB_highestWeight_ge_half (hodd : Odd (n + 1)) (i : Fin r) :
    (1 / 2 : ℝ) ≤ (weight i).re := by
  have h := (genuine_paired_highestWeight_abs_re C hp hV ρ hρ E hz hx hg Ξ weight H i).2
  rwa [abs_of_nonneg (compact_highestWeight_short_nonneg C hp hV ρ hρ Ξ weight H hodd i)] at h

/-- The natural first-coordinate excess and its full compact norm contribution are derived. -/
theorem genuine_typeB_first_norm_excess (hodd : Odd (n + 1)) (hr : 1 ≤ r) :
    ∃ a : ℕ, (weight ⟨0, hr⟩).re = a + 1 / 2 ∧
      (∑ i : Fin r, (1 / 2 + twiceCompactRho true i) ^ 2) +
          (a : ℝ) * (4 * ((r : ℕ) : ℝ) - 1 + a) ≤
        ∑ i : Fin r, ((weight i).re + twiceCompactRho true i) ^ 2 := by
  obtain ⟨m, hm, he⟩ := genuine_paired_highestWeight_lattice C hp hV ρ hρ E hz hx hg Ξ weight H ⟨0, hr⟩
  have hre : (weight ⟨0, hr⟩).re = (m : ℝ) / 2 := by rw [he]; simp
  obtain ⟨a, ha⟩ := odd_half_nonneg_exists_nat m hm (by
    rw [← hre]
    exact compact_highestWeight_short_nonneg C hp hV ρ hρ Ξ weight H hodd ⟨0, hr⟩)
  refine ⟨a, hre.trans ha, ?_⟩
  exact typeB_shifted_norm_first_excess hr (fun i ↦ (weight i).re)
    (genuine_typeB_highestWeight_ge_half C hp hV ρ hρ E hz hx hg Ξ weight H hodd)
    (a : ℝ) (hre.trans ha)

/-- The two-plane comparison on the original representation, conditional on its circle-weight inequality. -/
theorem genuine_twoPlane_norm_of_circle_weight (hodd : Odd (n + 1)) (hr : 1 ≤ r)
    (k : ℕ) (hk : 2 ≤ k) (hkr : k ≤ 2 * r + 1) (t : ℝ)
    (hc : (k : ℝ) ≤ |t| + (weight ⟨0, hr⟩).re) :
    (∑ i : Fin r, (1 / 2 + twiceCompactRho true i) ^ 2) + ((k : ℝ) - 1 / 2) ^ 2 ≤
      (∑ i : Fin r, ((weight i).re + twiceCompactRho true i) ^ 2) + t ^ 2 := by
  obtain ⟨a, ha, _⟩ := genuine_typeB_first_norm_excess C hp hV ρ hρ E hz hx hg Ξ weight H hodd hr
  apply twoPlane_shifted_norm_of_circle_bound hr (fun i ↦ (weight i).re)
    (genuine_typeB_highestWeight_ge_half C hp hV ρ hρ E hz hx hg Ξ weight H hodd)
    a ha k hk hkr t
  apply max_le
  · rw [ha] at hc
    linarith
  · exact abs_nonneg t

end ClassicalFPP.SpinClifford
