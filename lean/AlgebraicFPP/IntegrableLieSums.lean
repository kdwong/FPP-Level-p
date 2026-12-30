import SharedGK.Modules.Basic
import AlgebraicFPP.IntegrableLieModules
import ClassicalFPP.SemisimpleCompleteReducibility
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing L] [LieAlgebra ℂ L] (j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ L)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]

theorem rationalOn_of_simple [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (H : ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [LieRingModule L M]
      [LieModule ℂ L M] [FiniteDimensional ℂ M] [LieModule.IsIrreducible ℂ L M],
      RationalOn j M) [FiniteDimensional ℂ V] : RationalOn j V := by
  classical
  suffices h : ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [LieRingModule L M]
      [LieModule ℂ L M] [FiniteDimensional ℂ M], Module.finrank ℂ M ≤ n →
        RationalOn j M from h _ V le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ _ _ hn
    cases subsingleton_or_nontrivial M with
    | inl h =>
      letI := h
      exact ⟨TauCeti.Comodule.trivial,fun _ _ ↦ Subsingleton.elim _ _⟩
    | inr h =>
      letI := h
      by_cases he : ∀ S : LieSubmodule ℂ L M, S ≠ ⊥ → S = ⊤
      · letI : LieModule.IsIrreducible ℂ L M := LieModule.IsIrreducible.mk he
        exact H M
      push Not at he
      obtain ⟨S,hb,ht⟩ := he
      have hsplit : TauCeti.HasInvariantOutsideIrreducible.{0} ℂ L :=
        semisimple_hasInvariantOutsideIrreducible
      obtain ⟨T,hT⟩ := hsplit.exists_isCompl S
      have hT' : T ≠ ⊤ := by
        intro e
        apply hb
        simpa [e] using hT.disjoint.eq_bot
      have hl (U : LieSubmodule ℂ L M) (hu : U ≠ ⊤) :
          Module.finrank ℂ U < n :=
        lt_of_lt_of_le (Submodule.finrank_lt (show U.toSubmodule ≠ ⊤ from
          fun h ↦ hu (LieSubmodule.toSubmodule_injective h))) hn
      have hS := ih _ (hl S ht) S le_rfl
      have hR := ih _ (hl T hT') T le_rfl
      let e := Submodule.prodEquivOfIsCompl S.toSubmodule T.toSubmodule
        (LieSubmodule.isCompl_toSubmodule.mpr hT)
      exact rationalOn_sum j hS hR e (fun x v w ↦ (lie_add x (v : M) (w : M)).symm)

end InvariantDifferentials
end ABPTV
end ClassicalFPP
