import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralOperatorFamily
import AlgebraicFPP.IntegralFlagComparison

/-! Ordinary adjacent integrals and the positive standard theorem on the grouped Levi. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
open SectionSeven SectionSeven.SignedOrder
namespace OrthogonalAxes

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)

open IntegralDatum RowRotation BlockAxes WithConv OrdinaryInduction SectionFour
open Langlands.HarishChandra PlaneFlags Module
namespace LineAxes

/-- The standard operators on a family of ordinary flags for one
untwisted coefficient. The grading at the initial quotient is a
positive refinement of the real exponents. -/
def AssociatedIntegrals (P : CartanPair A
      (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    [P.pairCoordinates.Presentation]
    (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    (K : ABPTV.CompactRealization A) (E : CompactWeightData P) : Prop :=
  ∀ {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b))
      (R.c+R.d) R.c)
    (M : LineAxes P hθ f) (hf : 0 < R.f) (d : Actions P f)
    (a : Grade R.blockNumber), (∀ i, 0 < a.val i) → Function.Injective a.val →
      (∀ i j, R.exponents i < R.exponents j → a.val i < a.val j) →
    let W := M.blocks hf
    let L := splitLevi P (W.F.H a.val)
    ∀ [pr : L.Presentation] (D : PlaneFlags P L (Fin R.blockNumber → ℂ) R.blockNumber),
      (∀ b, IsFlag P (rationalStabilizerRestriction P.adjoint (W.F.H a.val))
        (W.F.H b.val) (D.flag b)) →
      (∀ b X, (D.split b).projection X = (W.dual a).coordinates X.val) →
      ∀ Z : Representations.{0} L, Z.IsIrreducible → FiniteTypeMultiplicities Z.coaction →
        M.IsDiscreteDatum hf d a Z →
        ∃ w : Basis (Fin R.r → Bool × ℕ) ℂ Z.V,
          W.IntegralFormula a K D Z E (d.first K) (d.second K) w


theorem AssociatedIntegrals.operators (K : ABPTV.CompactRealization A) (E : CompactWeightData P)
    (h : AssociatedIntegrals P hθ K E) : IntegralOperators P hθ K E := by
  intro R f M hf d a ha hi ho W L pr D hD hχ Z hz hh hd
  obtain ⟨w,H⟩ := h f M hf d a ha hi ho D hD hχ Z hz hh hd
  exact H.factors W a K D Z E (d.first K) (d.second K)

#print axioms AssociatedIntegrals.operators
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
