import AlgebraicFPP.CoveringCharacter

/-! Isomorphisms on a covering after translation by a common line. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour SectionSeven

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) l} [Q.Presentation]
  {Γ : PairConjugation P} {γ : PairConjugation Q} (L : PairCover Γ γ)
  (χ : PairCharacter Q)
local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B

namespace SectionSeven.PairCover
open Representations
variable (X Y : Representations.{0} P)

/-- Full faithfulness on the underlying linear maps. -/
theorem shifted_intertwines (f : X.V →ₗ[ℂ] Y.V) :
    (L.shifted χ X).Intertwines (L.shifted χ Y) f ↔ X.Intertwines Y f := by
  unfold shifted
  rw [pairCharacterTwist_intertwines_iff]
  have ht := corestrict_colinear_iff L.coordinates.toCoalgHom L.injective X.coaction Y.coaction f
  constructor
  · intro h
    have he := h.2
    unfold coact at he
    rw [L.pull_coaction X,L.pull_coaction Y] at he
    refine ⟨?_,(ht.mp he.symm).symm⟩
    intro x v
    obtain ⟨y,rfl⟩ := L.lie.surjective x
    exact h.1 y v
  intro h
  refine ⟨fun x v ↦ h.1 (L.lie x) v,?_⟩
  unfold coact
  rw [L.pull_coaction X,L.pull_coaction Y]
  exact (ht.mpr h.2.symm).symm

theorem shifted_iso_iff :
    Nonempty (L.shifted χ X ≅ L.shifted χ Y) ↔ Nonempty (X ≅ Y) := by
  constructor
  · rintro ⟨e⟩
    let f := linearMap e.hom
    have h := (L.shifted_intertwines χ X Y f).mp (morphism_intertwines e.hom)
    exact ⟨isoOfBijective (ofMap f h)
      ⟨injective_of_mono e.hom,surjective_of_epi e.hom⟩⟩
  rintro ⟨e⟩
  let f := linearMap e.hom
  have h := (L.shifted_intertwines χ X Y f).mpr (morphism_intertwines e.hom)
  exact ⟨isoOfBijective (ofMap f h)
    ⟨injective_of_mono e.hom,surjective_of_epi e.hom⟩⟩

end SectionSeven.PairCover

end ClassicalFPP
