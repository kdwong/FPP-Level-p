import SharedGK.Modules.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Semisimple

noncomputable section

open Representation
open scoped MonoidAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

/-- Any nonzero map on a semisimple compact representation is nonzero
on an irreducible compact subrepresentation. The map need not itself
intertwine the entire compact action. -/
theorem exists_detected_atom_of_semisimple
    {K V E : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ]
    (f : V →ₗ[ℂ] E) (hf : f ≠ 0) :
    ∃ U : Subrepresentation ρ, IsAtom U ∧ ∃ x ∈ U.toSubmodule, f x ≠ 0 := by
  classical
  let ι := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  let _ : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  let S : Set (Subrepresentation ρ) := {U | IsAtom U}
  let V₀ : Submodule ℂ V := ⨆ U : S, U.val.toSubmodule
  have hstable (k : K) : V₀ ≤ V₀.comap (ρ k) := by
    refine iSup_le fun U v hv ↦ ?_
    exact (le_iSup (fun T : S ↦ T.val.toSubmodule) U) (U.val.apply_mem_toSubmodule k hv)
  let W : Subrepresentation ρ := ⟨V₀, fun k _ hv ↦ hstable k hv⟩
  have hW : (⊤ : Subrepresentation ρ) ≤ W := by
    apply ι.le_iff_le.mp
    rw [← sSup_atoms_le_eq (ι ⊤)]
    apply sSup_le
    intro U hU
    have hu : ι.symm U ∈ S := (ι.symm.isAtom_iff U).mpr hU.1
    have hle : ι.symm U ≤ W := le_iSup (fun T : S ↦ T.val.toSubmodule) ⟨ι.symm U, hu⟩
    exact (ι.apply_symm_apply U).symm.le.trans (ι.monotone hle)
  by_contra h
  apply hf
  apply LinearMap.ext
  intro x
  have hx : x ∈ V₀ := hW (by trivial)
  have hzero : V₀ ≤ f.ker := iSup_le fun U y hy ↦ by
    by_contra hne
    exact h ⟨U.val, U.property, y, hy, hne⟩
  exact hzero hx

/-- In the restriction comparison for a wall, injectivity may be proved
by testing the constituents under the coarsened block group. The
evaluation is tested after the compact change of frame. -/
theorem compactWallFactor_injective_of_framed_coarse_atoms
    {K L G F S T U V E : Type*} [Group K] [Group L] [Group G]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (i : L →* K) (j : L →* G)
    (τ : Representation ℂ K F) (θ : Representation ℂ G F)
    [IsSemisimpleRepresentation θ] (a : Representation.Equiv (θ.comp j) (τ.comp i))
    (π : Representation ℂ K S) (π' : Representation ℂ K T)
    (ρ : Representation ℂ L U) (ρ' : Representation ℂ L V)
    (R : IntertwiningMap (π.comp i) ρ) (R' : IntertwiningMap (π'.comp i) ρ')
    (A : π.IntertwiningMap π') (B : ρ.IntertwiningMap ρ')
    (ε : S →ₗ[ℂ] E) (ε₀ : U →ₗ[ℂ] E)
    (heval : ε₀.comp R.toLinearMap = ε)
    (hsep : ∀ f : τ.IntertwiningMap π, (∀ x, ε (f x) = 0) → f = 0)
    (hKS : ∀ x, R' (A x) = B (R x))
    (hlocal : ∀ (f : IntertwiningMap (θ.comp j) ρ) (C : Subrepresentation θ),
      IsAtom C → (∃ x ∈ C.toSubmodule, ε₀ (f x) ≠ 0) →
      ∃ x ∈ C.toSubmodule, B (f x) ≠ 0) :
    Function.Injective (IntertwiningMap.llcomp τ π π' A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra hne
  let fL : IntertwiningMap (τ.comp i) (π.comp i) :=
    ⟨f.toLinearMap, fun k ↦ f.isIntertwining' (i k)⟩
  let f₀ := R.comp (fL.comp a.toIntertwiningMap)
  have hε : ε₀.comp f₀.toLinearMap ≠ 0 := by
    intro h
    apply hne
    apply hsep
    intro x
    obtain ⟨y, rfl⟩ := a.toLinearEquiv.surjective x
    rw [← heval]
    exact LinearMap.congr_fun h y
  obtain ⟨C, hC, hnonzero⟩ := exists_detected_atom_of_semisimple θ _ hε
  obtain ⟨x, _, hBx⟩ := hlocal f₀ C hC hnonzero
  apply hBx
  change B (R (f (a x))) = 0
  rw [← hKS, show A (f (a x)) = 0 from DFunLike.congr_fun hf (a x), map_zero]

end ClassicalFPP.SectionFour
