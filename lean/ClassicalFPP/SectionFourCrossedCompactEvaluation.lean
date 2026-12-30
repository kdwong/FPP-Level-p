import SharedGK.Modules.Basic
import ClassicalFPP.AlgebraicKnappStein

/-! Compact transport when the inducing evaluations are given in different coordinates. -/

noncomputable section
namespace ClassicalFPP.SectionFour
open CategoryTheory

theorem compact_motion_of_fibre_evaluations
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation]
    {Λ ι I : Type} (S : Λ → ι → Representations.{0} P)
    (K : AlgebraicKnappSteinFamily S) (grade : ι → I → ℝ) (parameter : Λ → I → ℝ)
    (E : ι → ModuleCat.{0} ℂ) (W : ModuleCat.{0} ℂ)
    (ev : ∀ t a, (S t a).V →ₗ[ℂ] E a)
    (f : ∀ a, E a →ₗ[ℂ] W)
    (h : K.CompactInvariantOfCrossedParameters (W := W) grade parameter
      (fun t a ↦ (f a).comp (ev t a)))
    (u : Λ)
    (j : ∀ t a,
      letI := (S t a).coaction
      letI := (S u a).coaction
      TauCeti.Comodule.Hom ℂ A (S t a).V (S u a).V)
    (he : ∀ t a x, ev u a (j t a x) = ev t a x)
    (a b : ι) (hr : ∀ t, K.regular t a b)
    (hm : ∀ t p q, grade a p < grade a q → grade b q < grade b p →
      parameter t q - parameter t p = parameter u q - parameter u p)
    (t : Λ) (x : (S t a).V) :
    Representations.linearMap (K.operator u a b (hr u)) (j t a x) =
      j t b (Representations.linearMap (K.operator t a b (hr t)) x) :=
  h t u a b (hr t) (hr u) (hm t) (j t a) (j t b)
    (fun y ↦ congrArg (f a) (he t a y)) (fun y ↦ congrArg (f b) (he t b y)) x

end ClassicalFPP.SectionFour
