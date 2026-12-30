import ClassicalFPP.PositiveWeights

/-! Triangular families of real endomorphisms and their nonzero quotients. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ι : Type*} [Fintype ι] (A : ι → Module.End ℝ V)
  (p l : ι → ℝ)

/-- No hypothesis of linear independence on the weight vectors is needed. -/
theorem weight_in_quotient {J : Type*} [Fintype J]
    (v : J → V) (height : J → ℝ) (ν : J → ι → ℝ)
    (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hl : ∀ j i, A i (v j) - ν j i • v j ∈
      Submodule.span ℝ (v '' {k | height k < height j}))
    {d : ℝ} (hν : ∀ j, value p l (ν j) ≤ d)
    (N : Submodule ℝ V) (hn : N ≠ ⊤) :
    ∃ x, x ∉ N ∧ ∃ z : ι → ℝ, value p l z ≤ d ∧ ∀ i, A i x - z i • x ∈ N := by
  have h : {j | v j ∉ N}.Nonempty := by
    by_contra h
    apply hn
    apply top_unique
    rw [← hv,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact Classical.byContradiction fun hj ↦ h ⟨j,hj⟩
  obtain ⟨j,hj,hm⟩ := Set.exists_min_image _ height (Set.toFinite _) h
  refine ⟨v j,hj,ν j,hν j,fun i ↦ ?_⟩
  have hs : Submodule.span ℝ (v '' {k | height k < height j}) ≤ N := by
    rw [Submodule.span_le]
    rintro _ ⟨k,hk,rfl⟩
    exact Classical.byContradiction fun hh ↦ (show height k < height j from hk).not_ge (hm k hh)
  exact hs (hl j i)

/-- The annihilator condition follows if every nonzero invariant
subspace of the dual contains the distinguished functional. -/
theorem annihilator_of_generation [FiniteDimensional ℝ V] (u : Module.Dual ℝ V)
    (hgen : ∀ M : Submodule ℝ (Module.Dual ℝ V), M ≠ ⊥ →
      (∀ i, ∀ f ∈ M, f.comp (A i) ∈ M) → u ∈ M)
    (N : Submodule ℝ V) (hn : N ≠ ⊤)
    (hi : ∀ i, ∀ x ∈ N, A i x ∈ N) : N ≤ LinearMap.ker u := by
  by_contra hc
  have hu : u ∉ N.dualAnnihilator := fun h ↦ hc fun x hx ↦
    LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator u).mp h x hx)
  have ht : N.dualAnnihilator ≠ ⊥ := fun h ↦ hn
    (Submodule.dualAnnihilator_eq_bot_iff.mp h)
  have hst : ∀ i, ∀ g ∈ N.dualAnnihilator, g.comp (A i) ∈ N.dualAnnihilator := by
    intro i g hg
    exact (Submodule.mem_dualAnnihilator _).mpr fun x hx ↦
      (Submodule.mem_dualAnnihilator _).mp hg _ (hi i x hx)
  exact hu (hgen _ ht hst)

end ClassicalFPP.PositiveResolvent
