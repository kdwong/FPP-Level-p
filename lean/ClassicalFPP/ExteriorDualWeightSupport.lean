import ClassicalFPP.ExteriorGradingSpectrum

noncomputable section

open Module
open scoped BigOperators

namespace ClassicalFPP.LieCochain

/-- A weight of a dual exterior power is the negative sum of the weights
of a subset of the prescribed cardinality in any simultaneous weight basis. -/
theorem exists_exterior_subset_of_dualWeight
    {H V I : Type*} [AddCommGroup V] [Module ℂ V] [Fintype I] [LinearOrder I]
    (A : H → Module.End ℂ V) (b : Basis I ℂ V) (a : I → H → ℂ)
    (hb : ∀ i h, A h (b i) = a i h • b i)
    (r : ℕ) (f : Module.Dual ℂ (⋀[ℂ]^r V)) (hf : f ≠ 0)
    (ζ : H → ℂ)
    (hζ : ∀ h x, -f (exteriorAction (A h) r x) = ζ h * f x) :
    ∃ t : Finset I, t.card = r ∧ ∀ h, ζ h = -(∑ i ∈ t, a i h) := by
  classical
  let E := b.exteriorPower r
  obtain ⟨t, ht⟩ : ∃ t, f (E t) ≠ 0 := by
    by_contra! hn
    exact hf (E.ext fun t ↦ (hn t).trans (LinearMap.zero_apply _).symm)
  refine ⟨t.val, t.property, fun h ↦ ?_⟩
  have he := hζ h (E t)
  have hE : exteriorAction (A h) r (E t) = (∑ i ∈ t.val, a i h) • E t :=
    exteriorAction_eigenbasis (A h) b (fun i ↦ a i h) (fun i ↦ hb i h) r t
  rw [hE, map_smul, smul_eq_mul, ← neg_mul] at he
  exact (mul_right_cancel₀ ht he).symm

end ClassicalFPP.LieCochain
