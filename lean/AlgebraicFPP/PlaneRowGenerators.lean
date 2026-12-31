import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTwoRows

/-! Commuting subalgebras from two lists of Lie generators. -/

noncomputable section
open Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {M : Type} [AddCommGroup M] [Module ℂ M]


namespace TwoRows

attribute [local instance 100] LieRing.ofAssociativeRing
variable {g I J : Type} [LieRing g] [LieAlgebra ℂ g]

def operators (d : g →ₗ⁅ℂ⁆ End ℂ M) (L : I → I → g) : Subalgebra ℂ (End ℂ M) :=
  Algebra.adjoin ℂ (Set.range fun i : I × I ↦ d (L i.1 i.2))

theorem mem (d : g →ₗ⁅ℂ⁆ End ℂ M) (L : I → I → g) (i j : I) :
    d (L i j) ∈ operators d L :=
  Algebra.subset_adjoin ⟨(i,j),rfl⟩

theorem commute_of_gen (d : g →ₗ⁅ℂ⁆ End ℂ M) (L : I → I → g) (x : End ℂ M)
    (h : ∀ i j, Commute x (d (L i j))) {a : End ℂ M} (ha : a ∈ operators d L) :
    Commute x a := by
  unfold operators at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨⟨i,j⟩,rfl⟩ := ha; exact h i j
  | algebraMap c => exact (Algebra.commutes c x).symm
  | add a b _ _ ha hb => exact ha.add_right hb
  | mul a b _ _ ha hb => exact ha.mul_right hb

theorem of_generators (d : g →ₗ⁅ℂ⁆ End ℂ M) (L : I → I → g) (R : J → J → g)
    (hcom : ∀ i j k m, ⁅L i j,R k m⁆ = 0)
    (hspan : Submodule.span ℂ (Set.range (fun i : I × I ↦ L i.1 i.2) ∪
      Set.range (fun i : J × J ↦ R i.1 i.2)) = ⊤)
    (hs : letI : LieRingModule g M := LieRingModule.compLieHom M d
          letI : LieModule ℂ g M := LieModule.compLieHom M d
          LieModule.IsIrreducible ℂ g M) :
    TwoRows (operators d L) (operators d R) := by
  constructor
  · intro a ha b hb v
    have eq : Commute b a := by
      refine commute_of_gen d L b (fun i j ↦ ?_) ha
      apply Commute.symm
      refine commute_of_gen d R _ (fun k m ↦ ?_) hb
      have he := congrArg d (hcom i j k m)
      rw [map_zero,d.map_lie,Ring.lie_def,sub_eq_zero] at he
      exact he
    exact DFunLike.congr_fun eq.symm.eq v
  intro W hl hr hw
  letI : LieRingModule g M := LieRingModule.compLieHom M d
  let _ : LieModule ℂ g M := LieModule.compLieHom M d
  let _ : LieModule.IsIrreducible ℂ g M := hs
  have h (x : g) (v : M) (hv : v ∈ W) : d x v ∈ W := by
    have hx : x ∈ Submodule.span ℂ (Set.range (fun i : I × I ↦ L i.1 i.2) ∪
        Set.range (fun i : J × J ↦ R i.1 i.2)) := by rw [hspan]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩
      · exact hl _ (mem d L i j) v hv
      exact hr _ (mem d R i j) v hv
    | zero => simp
    | add a b _ _ ha hb => rw [map_add,LinearMap.add_apply]; exact W.add_mem ha hb
    | smul c a _ ha => rw [map_smul,LinearMap.smul_apply]; exact W.smul_mem _ ha
  let Z : LieSubmodule ℂ g M := { W with lie_mem := fun {x v} hv ↦ h x v hv }
  exact congrArg LieSubmodule.toSubmodule
    ((eq_bot_or_eq_top Z).resolve_left fun e ↦ hw (congrArg LieSubmodule.toSubmodule e))

end TwoRows
end ClassicalFPP.SectionSeven
