import AlgebraicFPP.ConnectedLieMap
import AlgebraicFPP.ConnectedIntertwiningCharacter
import AlgebraicFPP.ConnectedPairCharacter
import AlgebraicFPP.CoveringCharacter

/-! An infinitesimal translation between two simple representations of a connected pair comes from a rational character. Skewness ensures unitarity. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [R : P.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
open CategoryTheory Representations

open SectionFour

include hc R in
theorem translation_of_lie_map (γ : PairConjugation P) (ℓ : g →ₗ⁅ℂ⁆ ℂ)
    (hℓ : ∀ x, ℓ (γ.lie x) = -conj (ℓ x))
    (X Y : Representations.{0} P) (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (f : X.V →ₗ[ℂ] Y.V) (hf : f ≠ 0)
    (h : ∀ x v, f (X.action x v) + ℓ x • f v = Y.action x (f v)) :
    ∃ χ : PairCharacter P, χ.differential = ℓ ∧ χ.IsUnitary γ ∧
      Nonempty (pairCharacterTwist χ X ≅ Y) := by
  letI := X.coaction
  letI := Y.coaction
  have hv : ∃ v, f v ≠ 0 := by
    by_contra! h'
    exact hf (LinearMap.ext h')
  obtain ⟨z,hz⟩ := character_of_intertwiner R.separates hc f hv
    (fun D ↦ ℓ (P.inclusion D)) (by
      intro D v
      have he := h (P.inclusion D) v
      rw [X.differential,Y.differential] at he
      exact sub_eq_iff_eq_add'.mpr he.symm)
  let χ : PairCharacter P :=
    ⟨z,ℓ,character_adjoint (P := P) hc ℓ,fun D ↦ (hz D).symm⟩
  refine ⟨χ,rfl,character_unitary hc χ γ hℓ,?_⟩
  refine iso_of_nonzero_lie_map hc (pairCharacterTwist χ X) Y
    (pairCharacterTwist_irreducible χ X hX) hY f hf ?_
  intro x v
  rw [pairCharacterTwist_action,map_add,map_smul]
  exact h x v

end ClassicalFPP.CompactFactor
