import LanglandsLean.RepresentationTheory.HarishChandra.Noetherian
import LanglandsLean.RepresentationTheory.HarishChandra.Hom
import Mathlib.RepresentationTheory.Irreducible

/-! # Maximal proper submodules and irreducible quotients -/

noncomputable section

open Langlands.RealCoveringGroups UniversalEnvelopingAlgebra Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- A finite set of Lie generators ensures existence of a maximal
proper simultaneous submodule.

Blueprint: harish_chandra.maximal_submodule
-/
theorem joint_coatom {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [Module.Finite ℂ g] [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ K V) {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hg : IsFinitelyGeneratedLieAction σ) :
    ∃ C : Subrepresentation (joint ρ σ), IsCoatom C := by
  let R := UniversalEnvelopingAlgebra ℂ g
  let a := lift ℂ σ
  let : Module R V := Module.compHom V a.toRingHom
  have : IsScalarTower ℂ R V := ⟨fun c u v ↦ LinearMap.congr_fun (map_smul a c u) v⟩
  have : Module.Finite R V := hg
  have := enveloping_noetherian g
  let F (S : Subrepresentation (joint ρ σ)) : Submodule R V :=
    { S.toSubmodule.toAddSubmonoid with
      smul_mem' := fun r v hv ↦
        TauCeti.UniversalEnvelopingAlgebra.smul_mem_of_forall_ι_smul_mem
          (P := S.toSubmodule) (fun X w hw ↦ by
            change lift ℂ σ (ι ℂ X) w ∈ S
            rw [lift_ι_apply]
            exact S.apply_mem_toSubmodule (FreeMonoid.of (.inr X)) hw) r v hv }
  have hw : WellFounded ((· > ·) : Subrepresentation (joint ρ σ) → _ → Prop) :=
    Subrelation.wf (fun {x y} h ↦ show F x > F y from ⟨h.le, fun ht ↦ h.not_ge ht⟩) (InvImage.wf F wellFounded_gt)
  have hn : (⊥ : Subrepresentation (joint ρ σ)) ≠ ⊤ := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact fun he ↦ hv (show v ∈ (⊥ : Subrepresentation (joint ρ σ)) from
      he.symm ▸ Submodule.mem_top)
  obtain ⟨C,hc,hm⟩ := hw.has_min {S | S ≠ ⊤} ⟨⊥,hn⟩
  exact ⟨C,hc,fun B h ↦ by_contradiction (fun he ↦ hm B he h)⟩

/-- A quotient with maximal proper kernel is irreducible.

Blueprint: harish_chandra.maximal_submodule
-/
theorem irreducible_of_coatom {k Γ V W : Type*} [Field k] [Monoid Γ]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {π : Representation k Γ V} {τ : Representation k Γ W}
    (q : π.IntertwiningMap τ) (hq : Function.Surjective q) (hc : IsCoatom (q.ker _ _)) :
    τ.IsIrreducible := by
  have : Nontrivial (Subrepresentation τ) := by
    refine ⟨⟨⊥,⊤,fun he ↦ hc.1 (top_unique fun v _ ↦ ?_)⟩⟩
    exact (show q v ∈ (⊥ : Subrepresentation τ) from he.symm ▸ Submodule.mem_top)
  constructor
  intro S
  let U : Subrepresentation π :=
    ⟨S.toSubmodule.comap q.toLinearMap, fun d v hv ↦ by
      change q (π d v) ∈ S
      rw [q.isIntertwining]
      exact S.apply_mem_toSubmodule d hv⟩
  have hu : q.ker _ _ ≤ U := by
    intro v hv
    change q v ∈ S
    rw [show q v = 0 from hv]
    exact S.toSubmodule.zero_mem
  rcases hu.eq_or_lt with he|hl
  · left
    refine bot_unique fun w hw ↦ ?_
    obtain ⟨v,rfl⟩ := hq w
    exact (show v ∈ q.ker _ _ from he.symm ▸ (show v ∈ U from hw))
  right
  refine top_unique fun w _ ↦ ?_
  obtain ⟨v,rfl⟩ := hq w
  exact (show v ∈ U from (hc.2 _ hl).symm ▸ Submodule.mem_top)

end Langlands.HarishChandra
