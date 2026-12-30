import AlgebraicFPP.CoverDescendingSpace
import AlgebraicFPP.CoverDescendingPair
import AlgebraicFPP.CoverFullyFaithful
import AlgebraicFPP.TangentCover

/-! The subrepresentation with coefficients in the image of the compact coordinate ring. -/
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
open RationalComodule SectionFour CompactFactor TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing
open Representations
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
namespace AlgebraicCover
variable {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates B h} [S : Q.Presentation]
  (F : AlgebraicCover P Q)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
  (Y : Representations.{0} Q)

/-- The subrepresentation given by descent to the quotient, with
its canonical inclusion after pullback. -/
structure DescendingPart (F : AlgebraicCover P Q) (Y : Representations.{0} Q) where
  obj : Representations.{0} P
  inclusion : F.pull obj ⟶ Y
  injective : Function.Injective (linearMap inclusion)
  image : LinearMap.range (linearMap inclusion) = F.descendingSpace Y

include R hc in
theorem tangent_surjective : Function.Surjective (coordinateTangentMap F.coordinates) := by
  refine coordinateTangentMap_surjective F.coordinates F.injective R.separates ?_ F.points hc
  intro z hz
  rcases hc (F.coordinates z) (by rw [← map_mul,hz]) with h | h
  · exact Or.inl (F.injective (h.trans (map_zero F.coordinates).symm))
  exact Or.inr (F.injective (h.trans (map_one F.coordinates).symm))

def part (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1) (Y : Representations.{0} Q) :
    F.DescendingPart Y := by
  let U := F.descendingSubmodule hc Y
  let d := (F.coaction_on_descending_space hc Y).choose
  have hd := (F.coaction_on_descending_space hc Y).choose_spec
  let ρ := U.asGK.action.comp F.lie.symm.toLieHom
  let X := Representations.ofCoefficients (P := P) U.asGK.V ρ d
    (F.descended_compatible U.asGK (F.tangent_surjective hc) d hd)
  have he : (F.pull X).coaction = U.asGK.coaction := by
    rw [F.pull_coaction X,show X.coaction = d from
      Representations.coaction_ofCoefficients _ _ _ _]
    exact hd
  have hι : (F.pull X).Intertwines Y U.inclusion := by
    refine ⟨?_,?_⟩
    · intro x v
      change U.inclusion (U.asGK.action (F.lie.symm (F.lie x)) v) = _
      rw [F.lie.symm_apply_apply]
      exact U.inclusion_intertwines.1 x v
    unfold Representations.coact
    rw [he]
    exact U.inclusion_intertwines.2
  exact ⟨X,ofMap U.inclusion hι,fun _ _ e ↦ Subtype.ext e,F.descending_space_range hc Y⟩

theorem image_of_pull (X : Representations.{0} P) (f : F.pull X ⟶ Y) (v : X.V) :
    linearMap f v ∈ F.descendingSpace Y := by
  have he := (morphism_intertwines f).2.symm
  unfold Representations.coact at he
  rw [F.pull_coaction X] at he
  letI := corestrictRationalComodule F.coordinates.toCoalgHom X.coaction
  letI := Y.coaction
  exact image_in_coordinate_range F.coordinates.toCoalgHom X.coaction Y.coaction
    ⟨linearMap f,he⟩ v

end AlgebraicCover

end ClassicalFPP
