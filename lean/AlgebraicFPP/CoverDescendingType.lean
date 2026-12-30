import AlgebraicFPP.CoverDescendingVector
import AlgebraicFPP.CoveringDescent
import SharedGK.CharacterTwists.InverseCharacter

/-! Descent after translation of one compact type. -/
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
namespace SectionSeven.PairCover

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) l} [Q.Presentation]
  {Γ : PairConjugation P} {γ : PairConjugation Q} (L : PairCover Γ γ)
  (χ : PairCharacter Q)
local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B
attribute [local instance 100] LieRing.ofAssociativeRing
variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B))]
  (hc : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
  (Y : Representations.{0} Q) (hi : Y.IsIrreducible) (hh : Y.IsHarishChandra)

include hc hi hh in
theorem of_descending_type (τ : CompactType A)
    (ho : (corestrictCompactType L.coordinates.toCoalgHom L.injective τ).Occurs Y.coaction) :
    ∃ X : Representations.{0} P, X.IsIrreducible ∧ X.IsHarishChandra ∧
      ∃ e : X.V ≃ₗ[ℂ] Y.V, ∀ x w, e (X.action (L.lie x) w) = Y.action x (e w) := by
  letI := corestrictRationalComodule L.coordinates.toCoalgHom τ.action
  letI := Y.coaction
  obtain ⟨f,hf⟩ := ho
  have h : ∃ w, f w ≠ 0 := by
    by_contra! h'
    exact hf (LinearMap.ext h')
  obtain ⟨w,hw⟩ := h
  exact L.of_descending_vector Y hc hi hh (f w) hw
    (image_in_coordinate_range L.coordinates.toCoalgHom τ.action Y.coaction f w)

include hc hi hh in
/-- Removing a character detected on a single compact type gives a
simple Harish-Chandra module of the quotient pair. -/
theorem of_translated_type (τ : CompactType A)
    (ho : (L.shiftedType χ τ).Occurs Y.coaction) :
    ∃ X : Representations.{0} P, X.IsIrreducible ∧ X.IsHarishChandra ∧
      ∃ e : X.V ≃ₗ[ℂ] Y.V, ∀ x w, e (X.action (L.lie x) w) +
        χ.differential x • e w = Y.action x (e w) := by
  let δ := corestrictCompactType L.coordinates.toCoalgHom L.injective τ
  let U := pairCharacterTwist (inversePairCharacter χ) Y
  have hi' : U.IsIrreducible := pairCharacterTwist_irreducible _ Y hi
  have hh' : U.IsHarishChandra := by
    apply (U.isHC_iff_of_simple hi').mpr
    unfold U
    rw [pairCharacterTwist_coaction]
    intro n d hd
    exact characterTwist_finiteMultiplicities (inversePairCharacter χ).value Y.coaction
      (fun t ↦ Y.admissible hh t.dim t.action t.simple) ⟨n,d,hd⟩
  have ho' : δ.Occurs U.coaction := by
    have h := ((δ.translated χ.value).translated_occurs Y.coaction χ.value⁻¹).mpr ho
    have he : (δ.translated χ.value).translated χ.value⁻¹ = δ := by
      exact (congrArg (fun z : GroupLike ℂ (B₀) ↦ (δ.translated z).translated χ.value⁻¹)
        (inv_inv χ.value).symm).trans (δ.translated_cancel χ.value⁻¹)
    rw [he] at h
    unfold U
    rw [pairCharacterTwist_coaction]
    exact h
  obtain ⟨X,hX,hhX,e₀,he⟩ := L.of_descending_type hc U hi' hh' τ ho'
  let e : X.V ≃ₗ[ℂ] Y.V := e₀
  refine ⟨X,hX,hhX,e,?_⟩
  intro x w
  have h : e (X.action (L.lie x) w) = Y.action x (e w) + (-χ.differential x) • e w :=
    (he x w).trans (pairCharacterTwist_action (inversePairCharacter χ) Y x (e w))
  refine (congrArg (fun v : Y.V ↦ v + χ.differential x • e w) h).trans ?_
  rw [neg_smul]
  abel

end SectionSeven.PairCover

end ClassicalFPP
