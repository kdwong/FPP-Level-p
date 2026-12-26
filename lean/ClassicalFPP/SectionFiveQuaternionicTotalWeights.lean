import ClassicalFPP.SectionFiveCompactPrefix

/-! The sum of the Cartan coordinates on a tensor product. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators Classical

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The weight of a common eigenvector for the sum is the sum of the weights. -/
theorem add_cartan_degrees {G V : Type*} [AddCommGroup G] [Module ℂ G]
    [AddCommGroup V] [Module ℂ V] (R : G →ₗ[ℂ] Module.End ℂ V)
    {X Y Z : G} (hZ : Z = X + Y) {u : V} {d b : ℕ}
    (hX : R X u = (d : ℂ) • u) (hY : R Y u = (b : ℂ) • u) :
    R Z u = ((d + b : ℕ) : ℂ) • u := by
  rw [hZ, map_add, LinearMap.add_apply, hX, hY, ← add_smul, Nat.cast_add]

variable {n : ℕ}
local notation "g" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "h" => minusculeCartan (I := Fin (n + 1))

set_option maxHeartbeats 800000 in
/-- For the diagonal Cartan element with every coordinate equal to one,
the spectral bound is the sum of the entries of the highest weight. -/
theorem minuscule_total_spectral_bounds
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] [LieModule.IsIrreducible ℂ g V]
    (μ : Weight (n + 1)) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v) :
    let T := LieModule.toEnd ℂ g V (minusculeDiagonal (fun _ : Fin (n + 1) ↦ (1 : ℂ))).val
    (⨆ c : ℂ, T.eigenspace c) = ⊤ ∧
      ∀ (c : ℂ) (w : V), w ≠ 0 → T w = c • w →
        c.re ≤ ∑ i : Fin (n + 1), (μ i : ℝ) := by
  simpa only [minusculePrefixElement, Fin.isLt, if_true] using
    minuscule_prefix_spectral_bounds μ v hv (n + 1)

end ClassicalFPP.SectionFive
