import ClassicalFPP.FiniteRealWeightForm

/-! Averaging a positive bilinear form over a finite group. -/

noncomputable section
open scoped BigOperators

namespace ClassicalFPP

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℝ V]

/-- The sum of the translates of a real bilinear form under a finite
group of real-linear automorphisms. -/
def finiteInvariantForm (ρ : G → (V ≃ₗ[ℝ] V))
    (B : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℝ V :=
  ∑ g : G, B.comp (ρ g).toLinearMap (ρ g).toLinearMap

theorem finiteInvariantForm_apply (ρ : G → (V ≃ₗ[ℝ] V))
    (B : LinearMap.BilinForm ℝ V) (x y : V) :
    finiteInvariantForm ρ B x y = ∑ g : G, B (ρ g x) (ρ g y) := by
  simp [finiteInvariantForm]

theorem finiteInvariantForm_symmetric (ρ : G → (V ≃ₗ[ℝ] V))
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) :
    (finiteInvariantForm ρ B).IsSymm := by
  refine ⟨?_⟩
  intro x y
  rw [finiteInvariantForm_apply, finiteInvariantForm_apply]
  apply Finset.sum_congr rfl
  intro g _
  exact hB.eq (ρ g x) (ρ g y)

theorem finiteInvariantForm_positive (ρ : G → (V ≃ₗ[ℝ] V))
    (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x : V, x ≠ 0 → 0 < B x x)
    (x : V) (hx : x ≠ 0) :
    0 < finiteInvariantForm ρ B x x := by
  rw [finiteInvariantForm_apply]
  apply Finset.sum_pos'
  · intro g _
    exact le_of_lt (hB (ρ g x) (fun hz => hx ((ρ g).injective (hz.trans (map_zero _).symm))))
  · refine ⟨1, Finset.mem_univ _, ?_⟩
    exact hB (ρ 1 x) (fun hz => hx ((ρ 1).injective (hz.trans (map_zero _).symm)))

/-- The averaged form is invariant under the given group action. -/
theorem finiteInvariantForm_invariant (ρ : G → (V ≃ₗ[ℝ] V))
    (hρ : ∀ g h : G, ∀ x : V, ρ g (ρ h x) = ρ (g * h) x)
    (B : LinearMap.BilinForm ℝ V) (h : G) (x y : V) :
    finiteInvariantForm ρ B (ρ h x) (ρ h y) = finiteInvariantForm ρ B x y := by
  rw [finiteInvariantForm_apply, finiteInvariantForm_apply]
  simp_rw [hρ]
  exact Finset.sum_equiv (Equiv.mulRight h) (fun _ => by simp)
    (fun _ _ => rfl)

end ClassicalFPP
