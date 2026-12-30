import AlgebraicFPP.CompactCharacterGeneration
import ClassicalFPP.SectionFourTrivialEnvelopingIntertwiner

/-! The action of a commuting operator on a generated submodule. -/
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

namespace CompactCharacter
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (ζ : k → ℂ) 

variable (W : Submodule ℂ V) (T : Module.End ℂ V)

/-- An operator commuting with the Lie action and preserving a
generating space preserves the generated submodule. -/
theorem generated_invariant (hc : ∀ X v, T (ρ X v) = ρ X (T v))
    (ht : ∀ v ∈ W, T v ∈ W) (w : V) (hw : w ∈ generated ρ W) :
    T w ∈ generated ρ W := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,hv,a,rfl⟩ := hy
    exact Submodule.subset_span ⟨T v,ht _ hv,a,
      (SectionThree.intertwines_enveloping_lift ρ ρ T hc a v).symm⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul z a _ ha => rw [map_smul]; exact Submodule.smul_mem _ z ha

/-- The indicated eigenspace of a commuting operator contains
the generated submodule whenever it contains the generators. -/
theorem generated_eigen (hc : ∀ X v, T (ρ X v) = ρ X (T v))
    (c : ℂ) (ht : ∀ v ∈ W, T v = c • v) (w : V) (hw : w ∈ generated ρ W) :
    T w = c • w := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,hv,a,rfl⟩ := hy
    rw [SectionThree.intertwines_enveloping_lift ρ ρ T hc,ht v hv,map_smul]
  | zero => rw [map_zero,smul_zero]
  | add a b _ _ ha hb => rw [map_add,ha,hb,smul_add]
  | smul z a _ ha => rw [map_smul,ha,smul_comm z]

end CompactCharacter
end ABPTV

end ClassicalFPP
