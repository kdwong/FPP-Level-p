import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRegularIntegrals
import AlgebraicFPP.IntegralFlagPositive

/-! The normalized comparison theorem on the closed cone in block coordinates. -/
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
variable {R : IntegralDatum} {F : SplitMatrices P R.blockNumber J}
local notation "Idx" => Fin R.blockNumber


open SectionFour SectionSeven
variable [P.pairCoordinates.Presentation]
    {M : Dual ℂ (Fin R.blockNumber → ℂ) → Grade R.blockNumber → Representations.{0} P.pairCoordinates}
    {E : Type} [AddCommGroup E] [Module ℂ E]

def BlockCone (F : SplitMatrices P R.blockNumber J)
    (η : Dual ℂ (Fin R.blockNumber → ℂ)) (a b : Grade R.blockNumber) : Prop :=
  ∀ β, F.Joint β → 0 < β a.val → β b.val < 0 →
    0 ≤ (η (fun i ↦ (blockCoroot R β i:ℂ))).re

theorem block_diagonal (F : SplitMatrices P R.blockNumber J) (η : Dual ℂ (Fin R.blockNumber → ℂ))
    (a : Grade R.blockNumber) : F.BlockCone (R := R) η a a :=
  fun _ _ hp hn ↦ (lt_asymm hp hn).elim

/-- The algebraic consequences of the normalized integral theorem on the
cone of regularity. Compact invariance is needed only when the full
complex evaluations on the crossed coroots agree. -/
structure BlockIntegrals (F : SplitMatrices P R.blockNumber J)
    (ev : ∀ η a, (M η a).V →ₗ[ℂ] E) where
  op : ∀ η a b, F.BlockCone (R := R) η a b → (M η a ⟶ M η b)
  diagonal : ∀ η a, op η a a (F.block_diagonal (R := R) η a) = 𝟙 (M η a)
  product : ∀ η a b c (h : F.BlockCone (R := R) η a b) (h' : F.BlockCone (R := R) η b c)
    (hh : F.BlockCone (R := R) η a c), op η a c hh = op η a b h ≫ op η b c h'
  same : ∀ t u a b (ht : F.BlockCone (R := R) t a b) (hu : F.BlockCone (R := R) u a b),
    (∀ β, F.Joint β → 0 < β a.val → β b.val < 0 →
      t (fun i ↦ (blockCoroot R β i:ℂ)) = u (fun i ↦ (blockCoroot R β i:ℂ))) →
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

variable {ev : ∀ η a, (M η a).V →ₗ[ℂ] E}

def BlockIntegrals.family (L : F.BlockIntegrals (R := R) ev) : AlgebraicKnappSteinFamily M where
  regular := F.BlockCone (R := R)
  operator := L.op
  diagonal := F.block_diagonal (R := R)
  identity := L.diagonal
  cocycle := L.product


#print axioms BlockIntegrals.family
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
