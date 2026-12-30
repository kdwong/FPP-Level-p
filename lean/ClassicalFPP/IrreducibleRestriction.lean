import SharedGK.Modules.Basic
import Mathlib.RepresentationTheory.Irreducible

/-! Irreducibility of a restriction implies irreducibility of the ambient representation. -/

namespace ClassicalFPP

/-- Every invariant subspace for the ambient action is invariant for a
restricted action. Thus irreducibility of a restriction suffices. -/
theorem irreducible_of_irreducible_restriction
    {k K G V : Type*} [Field k] [Monoid K] [Monoid G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (j : K →* G) [Representation.IsIrreducible (ρ.comp j)] :
    Representation.IsIrreducible ρ := by
  let F : Subrepresentation ρ → Subrepresentation (ρ.comp j) := fun S ↦
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun u _ hv ↦ S.apply_mem_toSubmodule (j u) hv }
  letI : Nontrivial (Subrepresentation ρ) := nontrivial_of_ne ⊥ ⊤ (fun h ↦
    bot_ne_top (show (⊥ : Subrepresentation (ρ.comp j)) = ⊤ from congrArg F h))
  refine ⟨fun S ↦ ?_⟩
  rcases eq_bot_or_eq_top (F S) with h | h
  · left
    apply Subrepresentation.toSubmodule_injective
    exact congrArg (fun P : Subrepresentation (ρ.comp j) ↦ P.toSubmodule) h
  · right
    apply Subrepresentation.toSubmodule_injective
    exact congrArg (fun P : Subrepresentation (ρ.comp j) ↦ P.toSubmodule) h

end ClassicalFPP
