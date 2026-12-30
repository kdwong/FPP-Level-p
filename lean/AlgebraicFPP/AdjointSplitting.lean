import AlgebraicFPP.CharacterRemainder

/-! Invariant representatives in quotients of the enveloping algebra. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open UniversalEnvelopingAlgebra RationalComodule
variable {g k : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  (j : k →ₗ⁅ℂ⁆ g)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ

/-- Every subspace of the enveloping algebra invariant under the
adjoint action of the given Lie subalgebra admits an invariant
complement. -/
def AdjointSplits : Prop :=
  ∀ S : Submodule ℂ (U), (∀ X a, a ∈ S → ⁅(i₀ (j X) : U),a⁆ ∈ S) →
    ∃ T : Submodule ℂ (U), IsCompl S T ∧ ∀ X a, a ∈ T → ⁅(i₀ (j X) : U),a⁆ ∈ T

variable {j}

/-- An invariant coset has an invariant representative. -/
theorem AdjointSplits.representative (h : AdjointSplits j)
    (S : Submodule ℂ (U)) (hs : ∀ X a, a ∈ S → ⁅(i₀ (j X) : U),a⁆ ∈ S)
    (u : U) (hu : ∀ X, ⁅(i₀ (j X) : U),u⁆ ∈ S) :
    ∃ t : U, (∀ X, Commute (i₀ (j X)) t) ∧ u - t ∈ S := by
  obtain ⟨T,ht,hT⟩ := h S hs
  have hm : u ∈ S ⊔ T := by rw [ht.sup_eq_top]; trivial
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hm
  refine ⟨b,fun X ↦ ?_,by rwa [add_sub_cancel_right]⟩
  have hw : ⁅(i₀ (j X) : U),b⁆ ∈ S ⊓ T := by
    refine ⟨?_,hT X b hb⟩
    have hz := S.sub_mem (hu X) (hs X a ha)
    rwa [lie_add,add_sub_cancel_left] at hz
  rw [ht.inf_eq_bot,Submodule.mem_bot] at hw
  exact sub_eq_zero.mp hw

open TauCeti.UniversalEnvelopingAlgebra in
theorem AdjointSplits.character (h : AdjointSplits j) (ζ : k → ℂ) :
    CharacterIdealSplits j ζ := by
  intro n
  exact h _ (fun X a ha ↦ ⟨lie_ι_mem_pbwFiltrationPrevious n (j X) ha.1,
    compactCharacterIdeal_stable j ζ X a ha.2⟩)

end ABPTV

end ClassicalFPP
