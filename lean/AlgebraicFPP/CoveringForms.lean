import AlgebraicFPP.CoveringCharacter
import ClassicalFPP.RealPointHermitianAlgebraic
import ClassicalFPP.SectionFourCharacterTwistForms

/-! Descent of invariant Hermitian forms through a covering and a unitary twist. -/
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
variable (X : Representations.{0} P)

/-- The pullback of the real compact family on the cover separates
the coefficients downstairs. A Hermitian form therefore descends
without any choice of lifts of complex points. -/
theorem form_of_pull (pts : SectionFive.CompactRealization γ)
    (H : (L.pull X).InvariantHermitianForm γ) :
    ∃ b : X.InvariantHermitianForm Γ, b.toForm = H.toForm := by
  refine ⟨{ toForm := H.toForm
            hermitian := H.hermitian
            lieInvariant := ?_
            compactInvariant := ?_ },rfl⟩
  · intro z v w
    obtain ⟨y,hy⟩ := L.lie.surjective z
    change L.lie y = z at hy
    subst z
    have h := H.lieInvariant y v w
    change H.toForm (X.action (L.lie y) v) w =
      H.toForm v (-X.action (L.lie (γ.lie y)) w) at h
    rw [L.lie_conjugation] at h
    exact h
  · obtain ⟨ε,hsep,_,hfixed⟩ := pts
    refine hermitian_at_complexPoints_of_fixedPoints Γ.coordinate X.coaction H.toForm
      (fun k ↦ toConv ((ε k).ofConv.comp L.coordinates.toAlgHom)) ?_ ?_ ?_
    · intro x y he
      exact L.injective (hsep _ _ he)
    · intro k
      rw [coordinatePoint_pull_conjugation L.coordinates Γ.coordinate γ.coordinate
        L.compact_conjugation,hfixed]
    intro k v w
    have hh := H.compactInvariant (ε k) v w
    rw [hfixed,L.pull_coaction X,pairCoordinate_corestrict_atPoint,
      pairCoordinate_corestrict_atPoint] at hh
    exact hh

theorem form_of_shifted (pts : SectionFive.CompactRealization γ) (hχ : χ.IsUnitary γ)
    (H : (L.shifted χ X).InvariantHermitianForm γ) :
    ∃ b : X.InvariantHermitianForm Γ, b.toForm = H.toForm :=
  L.form_of_pull X pts (pairCharacterUntwistForm χ γ hχ (L.pull X) H)

theorem form_to_shifted (hχ : χ.IsUnitary γ) (b : X.InvariantHermitianForm Γ) :
    ∃ H : (L.shifted χ X).InvariantHermitianForm γ, H.toForm = b.toForm := by
  obtain ⟨G,hG⟩ := L.pull_form X b
  exact ⟨pairCharacterTwistForm χ γ hχ (L.pull X) G,hG⟩

end SectionSeven.PairCover

end ClassicalFPP
