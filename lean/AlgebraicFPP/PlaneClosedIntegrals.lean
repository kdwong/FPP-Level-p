import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAffineIntegrals

/-! Compact specialization of the normalized integral on a closed chamber. -/
noncomputable section
open CategoryTheory Matrix Module LieAlgebra Langlands.RealCoveringGroups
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
variable [P.pairCoordinates.Presentation] {M : Dual ℂ (Fin r → ℂ) → Grade r → Representations.{0} P.pairCoordinates}
  {E : Type} [AddCommGroup E] [Module ℂ E]

/-- Nonnegative real parts for the *crossed* restricted coroots. -/
def ClosedCone (η : Dual ℂ (Fin r → ℂ)) (a b : Grade r) : Prop :=
  ∀ β, F.Joint β → 0 < β a.val → β b.val < 0 →
    0 ≤ (η (fun i ↦ (corootOf β i:ℂ))).re

theorem closed_diagonal (η : Dual ℂ (Fin r → ℂ)) (a : Grade r) :
    F.ClosedCone η a a :=
  fun _ _ hp hn ↦ (lt_asymm hp hn).elim

/-- The algebraic consequences of the normalized integral theorem on the
cone of regularity. Compact invariance is needed only when the full
complex evaluations on the crossed coroots agree. -/
structure ClosedIntegrals (F : SplitMatrices P r J)
    (ev : ∀ η a, (M η a).V →ₗ[ℂ] E) where
  op : ∀ η a b, F.ClosedCone η a b → (M η a ⟶ M η b)
  diagonal : ∀ η a, op η a a (F.closed_diagonal η a) = 𝟙 (M η a)
  product : ∀ η a b c (h : F.ClosedCone η a b) (h' : F.ClosedCone η b c)
    (hh : F.ClosedCone η a c), op η a c hh = op η a b h ≫ op η b c h'
  same : ∀ t u a b (ht : F.ClosedCone t a b) (hu : F.ClosedCone u a b),
    (∀ β, F.Joint β → 0 < β a.val → β b.val < 0 →
      t (fun i ↦ (corootOf β i:ℂ)) = u (fun i ↦ (corootOf β i:ℂ))) →
    letI := (M t a).coaction
    letI := (M u a).coaction
    letI := (M t b).coaction
    letI := (M u b).coaction
    ∀ (i : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (M t a).V (M u a).V)
      (j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (M t b).V (M u b).V),
      (∀ x, ev u a (i x) = ev t a x) →
      (∀ x, ev u b (j x) = ev t b x) →
      ∀ x, Representations.linearMap (op u a b hu) (i x) =
        j (Representations.linearMap (op t a b ht) x)

variable {F} {ev : ∀ η a, (M η a).V →ₗ[ℂ] E}

def ClosedIntegrals.family (L : F.ClosedIntegrals ev) : AlgebraicKnappSteinFamily M where
  regular := F.ClosedCone
  operator := L.op
  diagonal := F.closed_diagonal
  identity := L.diagonal
  cocycle := L.product

variable {k : ℝ} {η : Dual ℂ (Fin r → ℂ)} {z : Fin r → ℝ}

/-- The real part determines the value of a real parameter on each coroot. -/
theorem Joint.restrict_coroot {β : (Fin r → ℝ) → ℝ} (h : F.Joint β)
    (he : η = parameter (k:ℂ) z) :
    η (fun i ↦ (corootOf β i:ℂ)) = (corootValue k β z : ℂ) := by
  rw [he,corootValue,h.eval_coroot,Complex.ofReal_re]

#print axioms ClosedIntegrals.family
#print axioms Joint.restrict_coroot
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
