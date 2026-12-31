import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNormalizesProduct
import AlgebraicFPP.PlaneRowGenerators

/-! The normalizer of the even row algebra preserves the two tensor factors. -/
noncomputable section
open Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.TwoRows
variable {M : Type} [AddCommGroup M] [Module ℂ M]
  {A B : Subalgebra ℂ (End ℂ M)} {u : M}
  (h : TwoRows A B) (P : TopProjection A u) (hu : u ≠ 0)
local notation "V" => cyclic A u
local notation "X" => cyclic B u
local notation "f" => multiply A B u


attribute [local instance 100] LieRing.ofAssociativeRing
variable {g I : Type} [LieRing g] [LieAlgebra ℂ g]

theorem normalizes_of_generators (d : g →ₗ⁅ℂ⁆ End ℂ M) (L : I → I → g)
    (S : M ≃ₗ[ℂ] M)
    (hs : ∀ i j, ∃ b ∈ operators d L, ∀ v, S (d (L i j) v) = b (S v)) :
    Normalizes (operators d L) S := by
  intro a ha
  unfold operators at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨⟨i,j⟩,rfl⟩ := ha
    exact hs i j
  | algebraMap c =>
    refine ⟨c • 1,(operators d L).smul_mem (operators d L).one_mem _,fun v ↦ ?_⟩
    exact map_smul S c v
  | add a b _ _ ha hb =>
    obtain ⟨a',ha',ea⟩ := ha
    obtain ⟨b',hb',eb⟩ := hb
    exact ⟨a'+b',(operators d L).add_mem ha' hb',fun v ↦ by
      rw [LinearMap.add_apply,map_add,ea,eb,LinearMap.add_apply]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a',ha',ea⟩ := ha
    obtain ⟨b',hb',eb⟩ := hb
    exact ⟨a'*b',(operators d L).mul_mem ha' hb',fun v ↦ by
      rw [End.mul_apply,ea,eb,End.mul_apply]⟩

#print axioms normalizes_of_generators
end ClassicalFPP.SectionSeven.TwoRows
