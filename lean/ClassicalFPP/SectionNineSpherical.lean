import ClassicalFPP.SectionNineFactorization

/-! The sign on the first nontrivial spherical multiplicity space in Lemma 9.1. -/
noncomputable section
namespace ClassicalFPP.SectionNine

variable {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {G : Gap ν d}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A normalized self-adjoint family satisfying the simple exchange
identities is negative in some direction at the original parameter. -/
theorem Intertwiners.negative (F : Intertwiners G V) (hν : Antitone ν)
    (w : Equiv.Perm (Fin (n+1))) (hw : ∀ i, ν (w i) = -ν i)
    (g : LinearMap.BilinForm ℝ V)
    (hc : Continuous fun p : V × V ↦ g p.1 p.2)
    (hp : ∀ v, v ≠ 0 → 0 < g v v)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v u, g (F.A w t v) u = g (F.A w t u) v) :
    ∃ v, g (F.A w 0 v) v < 0 := by
  have hn : F.diagonal G.direction ≠ 0 := fun h ↦
    G.direction_ne_zero (F.faithful _ (G.direction_traceless w hw) h)
  obtain ⟨B, es, hB, he, ht⟩ := F.factorization hν w
  rw [G.direction_reversed w hw, map_neg] at he
  rw [ht 0 le_rfl]
  apply spherical_negative g hc hp B es _ _ hn hB he
  intro t ht' v u
  have h := hs t ht' v u
  rw [ht t ht'] at h
  exact h

end ClassicalFPP.SectionNine
