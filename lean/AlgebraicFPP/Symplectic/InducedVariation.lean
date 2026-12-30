import AlgebraicFPP.Symplectic.CompactVariation
import AlgebraicFPP.OrdinaryImageReciprocity
import ClassicalFPP.OrdinaryCompactFixedFibre

/-! The two affine families for normalized ordinary induction. -/

noncomputable section
open CategoryTheory WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (Z : Representations.{0} L)

/-- Two split characters varying in the same direction, with a common
inducing representation. The compact group and its intersection with
the parabolic have the usual infinitesimal spanning properties. -/
structure ParallelCharacters where
  χ : Bool → ℂ → PairCharacter N.parabolicData.parabolicPair
  trivial : ∀ s t, ((χ s t).value : B) = 1
  ζ : Module.Dual ℂ g
  vanishes : ∀ D, ζ (P.inclusion D) = 0
  difference : ∀ s t (X : N.parabolicData.parabolic),
    (χ s t).differential X - (χ s 0).differential X = t * ζ X.val
  span : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
  intersection : ∀ x : N.parabolicData.parabolic, x.val ∈ P.inclusion.range →
    x ∈ N.parabolicData.parabolicPair.inclusion.range

namespace ParallelCharacters

variable {N} (R : ParallelCharacters N)
local notation:max "Std" s:arg t:arg => ((N.parameterFunctor (R.χ s t) hP).obj Z)
local notation:max "Ev" s:arg t:arg => (N.parameterEvaluation hP (R.χ s t) Z)
local notation:max "Base" => (Std true 0)

theorem identification (s : Bool) (t : ℂ) :
    ∃ E : (Base).V ≃ₗ[ℂ] (Std s t).V,
      E.toLinearMap.rTensor A ∘ₗ (Base).coact = (Std s t).coact ∘ₗ E.toLinearMap ∧
      ∀ x, Ev s t (E x) = Ev true 0 x := by
  letI := (Base).coaction
  letI := (Std s t).coaction
  obtain ⟨j,hj,he⟩ := N.exists_parameterCompactEquiv_of_fixed_fibre hP (R.χ true 0) Z
    (R.χ s t) (R.trivial true 0) (R.trivial s t)
    (fun _ _ _ c ↦ N.compactEvaluation_bijective hP _ Z R.span R.intersection c)
    (fun _ _ _ c ↦ N.compactEvaluation_bijective hP _ Z R.span R.intersection c)
  exact ⟨LinearEquiv.ofBijective j.toLinearMap hj,j.map_coact,he⟩

/-- In the compact realization the leading term at the identity follows
from the parabolic character difference and the compact tangent. -/
theorem difference_at_identity
    (E : ∀ s t, (Base).V ≃ₗ[ℂ] (Std s t).V)
    (hE : ∀ s t, (E s t).toLinearMap.rTensor A ∘ₗ (Base).coact =
      (Std s t).coact ∘ₗ (E s t).toLinearMap)
    (he : ∀ s t x, Ev s t (E s t x) = Ev true 0 x)
    (s : Bool) (t : ℂ) (X : g) (x : (Base).V) :
    Ev true 0 ((E s t).symm ((Std s t).action X (E s t x))) -
      Ev true 0 ((E s 0).symm ((Std s 0).action X (E s 0 x))) =
      (t * R.ζ X) • Ev true 0 x := by
  letI := (Base).coaction
  let j (u : ℂ) : letI := (Std s u).coaction; Hom ℂ A (Base).V (Std s u).V :=
    letI := (Std s u).coaction
    ⟨(E s u).toLinearMap,hE s u⟩
  have h := N.parameterEvaluation_action_sub_of_matched_compact_maps hP Z
    (χ₁ := R.χ s 0) (χ₂ := R.χ s t) (j 0) (j t)
    (fun u ↦ (he s 0 u).trans (he s t u).symm) (t • R.ζ)
    (R.difference s t) (fun y ↦ by simp [R.vanishes]) R.span X x
  have hi (u : ℂ) (y : (Std s u).V) : Ev true 0 ((E s u).symm y) = Ev s u y := by
    rw [← he s u,LinearEquiv.apply_symm_apply]
  rw [hi,hi,← he s 0 x]
  exact h

/-- Compact reciprocity supplies the identifications at every parameter. -/
def variation : CompactVariation (Base) Z.V := by
  choose E hE he using R.identification hP Z
  refine ⟨fun s t ↦ Std s t,E,hE,Ev true 0,?_,R.ζ,R.difference_at_identity hP Z E hE he⟩
  intro x hx
  exact N.parameterEvaluation_separating_compact_translates hP Z R.span (MonoidHom.id _)
    (fun a b h ↦ by
      apply (inferInstance : P.Presentation).separates
      intro p
      exact h (toConv p)) (R.χ true 0) x hx

end ParallelCharacters
end ClassicalFPP.OrdinaryInduction
