import AlgebraicFPP.CompactCharacterStability
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingLeadingSymbol

/-! Choice of a compact-invariant lower order term after subtraction of a central element. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra
variable {g k : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  (j : k →ₗ⁅ℂ⁆ g) (ζ : k → ℂ)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct
local notation "I₀" => compactCharacterIdeal j ζ
local notation "J₀" => Submodule.restrictScalars ℂ (I₀)
local notation "F₋" n:arg => pbwFiltrationPrevious ℂ g n
local notation "F₊" n:arg => pbwFiltration ℂ g n

/-- Existence of compact-stable complements to the filtered pieces of
the left ideal defined by the compact character. -/
def CharacterIdealSplits : Prop :=
  ∀ n : ℕ, ∃ T : Submodule ℂ (U), IsCompl ((F₋ n) ⊓ (J₀)) T ∧
    ∀ (X : k) (v : U), v ∈ T → ⁅(i₀ (j X) : U),v⁆ ∈ T

theorem commuting_remainder (hs : CharacterIdealSplits j ζ) (n : ℕ) (u : U)
    (hc : ∀ X, Commute (i₀ (j X)) u) (z : Z) (hu : u-z.val ∈ (F₋ n) ⊔ (J₀)) :
    ∃ w ∈ F₋ n, (∀ X, Commute (i₀ (j X)) w) ∧ u-z.val-w ∈ I₀ := by
  obtain ⟨T,hT,hT'⟩ := hs n
  obtain ⟨y,hy,b,hb,he⟩ := Submodule.mem_sup.mp hu
  have hm : y ∈ ((F₋ n) ⊓ (J₀)) ⊔ T := by rw [hT.sup_eq_top]; trivial
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hm
  have hwF : w ∈ F₋ n := by
    simpa only [add_sub_cancel_left] using (F₋ n).sub_mem hy hv.1
  have hwI : u-z.val-w ∈ I₀ := by
    rw [← he,add_sub_right_comm,add_sub_cancel_right]
    exact (J₀).add_mem hv.2 hb
  refine ⟨w,hwF,?_,hwI⟩
  intro X
  have hI := compactCharacterIdeal_stable j ζ X _ hwI
  have hz : ⁅(i₀ (j X) : U),z.val⁆ = 0 := by
    rw [LieRing.of_associative_ring_bracket,Subalgebra.mem_center_iff.mp z.property (i₀ (j X)),sub_self]
  have h₀ : ⁅(i₀ (j X) : U),u⁆ = 0 := sub_eq_zero.mpr (hc X).eq
  rw [lie_sub,lie_sub,hz,h₀,sub_zero,zero_sub] at hI
  have ht : ⁅(i₀ (j X) : U),w⁆ ∈ ((F₋ n) ⊓ (J₀)) ⊓ T :=
    ⟨⟨lie_ι_mem_pbwFiltrationPrevious n _ hwF,(Submodule.neg_mem_iff _).mp hI⟩,hT' X w hw⟩
  rw [hT.inf_eq_bot,Submodule.mem_bot] at ht
  exact sub_eq_zero.mp ht

end ClassicalFPP.ABPTV
