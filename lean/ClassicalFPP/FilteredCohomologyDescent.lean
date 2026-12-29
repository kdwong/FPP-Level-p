import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.BilinearMap

namespace ClassicalFPP

variable {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- If the successive filtration quotients are exact at the middle term
in filtration degrees below `r`, a cochain closed modulo filtration
degree `r` can be moved into that degree by subtracting a coboundary.
Its differential is preserved. -/
theorem exists_cochain_in_filtration_of_quotient_exact
    (b : U →ₗ[K] V) (d : V →ₗ[K] W) (hdb : d.comp b = 0)
    (F : ℕ → Submodule K V) (G : ℕ → Submodule K W) (hG : Antitone G)
    (r : ℕ) (hex : ∀ p < r, ∀ v ∈ F p, d v ∈ G (p + 1) →
      ∃ u, v - b u ∈ F (p + 1))
    (v : V) (hv : v ∈ F 0) (hdv : d v ∈ G r) :
    ∃ w ∈ F r, d w = d v ∧ v - w ∈ LinearMap.range b := by
  have aux (p : ℕ) (hp : p ≤ r) :
      ∃ w ∈ F p, d w = d v ∧ v - w ∈ LinearMap.range b := by
    induction p with
    | zero =>
        refine ⟨v, hv, rfl, ?_⟩
        rw [sub_self]
        exact Submodule.zero_mem _
    | succ p ih =>
        obtain ⟨w, hw, hdw, hsub⟩ := ih (Nat.le_of_succ_le hp)
        have hdw' : d w ∈ G (p + 1) := hdw.symm ▸ hG hp hdv
        obtain ⟨u, hu⟩ := hex p hp w hw hdw'
        have hzero : d (b u) = 0 := LinearMap.congr_fun hdb u
        refine ⟨w - b u, hu, ?_, ?_⟩
        · rw [map_sub, hzero, sub_zero, hdw]
        · rw [show v - (w - b u) = (v - w) + b u by
            simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_left_comm, add_comm]]
          exact Submodule.add_mem _ hsub (LinearMap.mem_range_self b u)
  exact aux r le_rfl

end ClassicalFPP

