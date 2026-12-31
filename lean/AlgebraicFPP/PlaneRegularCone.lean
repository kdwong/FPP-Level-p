import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualCoroot

/-! The regular cone for the inducing character on every crossed restricted coroot. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
namespace SplitMatrices
variable (F : SplitMatrices P r J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

open SectionFour SectionSeven
variable [P.pairCoordinates.Presentation] {a b : Grade r} {k : ℝ}
  {M : Ray → Grade r → Representations.{0} P.pairCoordinates}
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {ev : ∀ t a, (M t a).V →ₗ[ℂ] E} {e : Ray → Fin r → ℝ}
  {B : AlgebraicKnappSteinFamily M}

def corootValue (k : ℝ) (β : (Fin r → ℝ) → ℝ) (z : Fin r → ℝ) : ℝ :=
  (parameter (k:ℂ) z (fun i ↦ (corootOf β i : ℂ))).re

variable {F}

theorem crossed_value (hk : 0 < k) {β : (Fin r → ℝ) → ℝ}
    (hβ : F.Joint β) (ha : 0 < β a.val) (hb : β b.val < 0) :
    CrossedParameter id a b (corootValue k β) := by
  refine ⟨β,hβ.relative,ha,hb,k * (2 / squareNorm β),
    mul_pos hk (div_pos (by norm_num) (hβ.positive ha)),fun z ↦ ?_⟩
  rw [corootValue,hβ.eval_coroot,Complex.ofReal_re]

/-- The regularity and fixed-parameter comparison of the normalized
integral on the actual restricted roots of the Lie algebra. -/
structure OnCoroots (F : SplitMatrices P r J) (k : ℝ)
    (e : Ray → Fin r → ℝ) (B : AlgebraicKnappSteinFamily M)
    (ev : ∀ t a, (M t a).V →ₗ[ℂ] E) : Prop where
  regular : ∀ t a b, (∀ f, F.Joint f → 0 < f a.val → f b.val < 0 → 0 ≤ corootValue k f (e t)) → B.regular t a b
  same : ∀ t u a b (ht : B.regular t a b) (hu : B.regular u a b),
    (∀ f, F.Joint f → 0 < f a.val → f b.val < 0 → corootValue k f (e t) = corootValue k f (e u)) →
    letI := (M t a).coaction
    letI := (M u a).coaction
    letI := (M t b).coaction
    letI := (M u b).coaction
    ∀ (i : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (M t a).V (M u a).V)
      (j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (M t b).V (M u b).V),
      (∀ x, ev u a (i x) = ev t a x) →
      (∀ x, ev u b (j x) = ev t b x) →
      ∀ x, Representations.linearMap (B.operator u a b hu) (i x) =
        j (Representations.linearMap (B.operator t a b ht) x)

theorem OnCoroots.restrict (hk : 0 < k) (h : F.OnCoroots k e B ev) :
    OnRelativeRoots id e B ev where
  regular t d f hreg := h.regular t d f (fun _ hf ha hb ↦ hreg _ (crossed_value hk hf ha hb))
  same t u d f ht hu he := h.same t u d f ht hu (fun _ hf ha hb ↦ he _ (crossed_value hk hf ha hb))

#print axioms OnCoroots.restrict
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
