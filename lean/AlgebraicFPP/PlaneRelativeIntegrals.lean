import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRelativeRoots
import ClassicalFPP.AlgebraicKnappStein

/-! Specialization of the regularity and parameter dependence in
the standard integral theorem to a signed ordering of the planes. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 480000

namespace ClassicalFPP.SectionSeven.SignedOrder
open SectionFour

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  {r : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {s : ι → Spaces r}
  {M : Ray → Grade r → Representations.{0} P}
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {ev : ∀ t a, (M t a).V →ₗ[ℂ] E} {e : Ray → Fin r → ℝ}
  {B : AlgebraicKnappSteinFamily M}

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- Real coroot evaluations are positive multiples of the root
evaluations on the corresponding split elements. -/
def CrossedParameter (s : ι → Spaces r) (a b : Grade r)
    (f : (Fin r → ℝ) → ℝ) : Prop :=
  ∃ β, RelativeWeight s β ∧ 0 < β a.val ∧ β b.val < 0 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ z, f z = c * β z

/-- The regularity and dependence assertions of item 14 on an
ordinary integral. The antecedent is tested on relative roots. -/
structure OnRelativeRoots (s : ι → Spaces r)
    (e : Ray → Fin r → ℝ) (B : AlgebraicKnappSteinFamily M)
    (ev : ∀ t a, (M t a).V →ₗ[ℂ] E) : Prop where
  regular : ∀ t a b, (∀ f, CrossedParameter s a b f → 0 ≤ f (e t)) → B.regular t a b
  same : ∀ t u a b (ht : B.regular t a b) (hu : B.regular u a b),
    (∀ f, CrossedParameter s a b f → f (e t) = f (e u)) →
    letI := (M t a).coaction
    letI := (M u a).coaction
    letI := (M t b).coaction
    letI := (M u b).coaction
    ∀ (i : TauCeti.Comodule.Hom ℂ A (M t a).V (M u a).V)
      (j : TauCeti.Comodule.Hom ℂ A (M t b).V (M u b).V),
      (∀ x, ev u a (i x) = ev t a x) →
      (∀ x, ev u b (j x) = ev t b x) →
      ∀ x, Representations.linearMap (B.operator u a b hu) (i x) =
        j (Representations.linearMap (B.operator t a b ht) x)

theorem OnRelativeRoots.forward (h : OnRelativeRoots s e B ev)
    (t : Ray) (a b : Grade r) (hf : Forward (e t) a b) : B.regular t a b := by
  apply h.regular
  rintro f ⟨β,hβ,ha,hb,c,hc,he⟩
  rw [he]
  exact mul_nonneg hc.le (hf.all_relative hβ ha hb)

theorem OnRelativeRoots.fixed (h : OnRelativeRoots s e B ev) :
    B.CompactInvariantOfCrossedParameters (fun a ↦ w a.val) (fun t ↦ w (e t)) ev := by
  intro t u a b ht hu hx
  apply h.same t u a b ht hu
  rintro f ⟨β,hβ,ha,hb,c,_,he⟩
  have eq := equal_on_relative (x := e t) (y := e u)
    (fun i j hij ↦ hx i j hij.1 hij.2) hβ ha hb
  rw [he,he,eq]

#print axioms OnRelativeRoots.forward
#print axioms OnRelativeRoots.fixed
end ClassicalFPP.SectionSeven.SignedOrder
