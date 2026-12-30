import AlgebraicFPP.AngularWeights

/-! Functional calculus modulo a stable subspace. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Weights

set_option autoImplicit false
set_option maxHeartbeats 450000

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {L : End ℂ V} {D : Set ℂ} (h : Weights L D)

include h in
theorem quotient_weights (A : Submodule ℂ V) (ha : A ≤ A.comap L) :
    Weights (A.mapQ A L ha) Set.univ := by
  let T : End ℂ (V ⧸ A) := A.mapQ A L ha
  have hT (x : V) : A.mkQ (L x) = T (A.mkQ x) := rfl
  refine ⟨top_unique ?_, fun _ _ _ _ ↦ Set.mem_univ _⟩
  intro y hy
  clear hy
  obtain ⟨v,rfl⟩ := A.mkQ_surjective y
  induction v using h.induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
  | mem z _ v hv =>
    exact (le_iSup (fun a ↦ T.eigenspace a) z)
      (Module.End.mem_eigenspace_iff.mpr (by rw [← hT, hv, map_smul]))

/-- If the commutator maps into an invariant subspace annihilated by
evaluation, every function of the angular operator commutes with the
given action after evaluation. The given action need not preserve
that subspace. -/
theorem multiplier_commutes_mod (A : Submodule ℂ V) (ha : A ≤ A.comap L)
    (e : V →ₗ[ℂ] W) (he : A ≤ LinearMap.ker e)
    (R : End ℂ V) (hr : ∀ x, L (R x) - R (L x) ∈ A)
    (f : ℂ → ℂˣ) (x : V) :
    e (h.multiplier f (R x)) = e (R (h.multiplier f x)) := by
  let T : End ℂ (V ⧸ A) := A.mapQ A L ha
  have hT (v : V) : A.mkQ (L v) = T (A.mkQ v) := rfl
  have hR (v : V) : (A.mkQ.comp R) (L v) = T ((A.mkQ.comp R) v) := by
    change A.mkQ (R (L v)) = T (A.mkQ (R v))
    rw [← hT, eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hr v
  have k := h.quotient_weights A ha
  have hm : A.mkQ (h.multiplier f (R x)) = A.mkQ (R (h.multiplier f x)) :=
    (h.multiplier_natural k f A.mkQ hT (R x)).trans
      (h.multiplier_natural k f (A.mkQ.comp R) hR x).symm
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hm
  rw [← sub_eq_zero, ← map_sub]
  exact he hm

end ClassicalFPP.OrdinaryInduction.Angular.Weights
