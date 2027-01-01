import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralInitialQuotient
import AlgebraicFPP.IntegralSignatureOrder

/-! The ordinary lowest-type correspondence in the coordinates of Lemma 6.3.
A change in the subset of odd axes leaves all continuous parameters fixed. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 699000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven Axes IntegralDatum OrdinaryGrading OrdinaryGrading.RowRotation
open OrdinaryGrading.OrthogonalAxes.LineAxes

def IntegralDatum.withParity (R : IntegralDatum) (o : Finset (Fin R.f))
    (ho : o.card = R.odd.card) : IntegralDatum :=
  { R with odd := o, odd_bound := by rw [ho]; exact R.odd_bound }

theorem IntegralDatum.exponents_withParity (R : IntegralDatum) (o : Finset (Fin R.f))
    (ho : o.card = R.odd.card) :
    (R.withParity o ho).exponents = R.exponents := rfl

/-- The ordinary quotient attached to a fixed Cartan parameter, before
any motion. The axis of determinant correction can be chosen on the
large side. The small side has the prescribed signed highest weight. -/
def QuotientAtParameter {a b ε δ u s η ζ : ℕ}
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (z : Placements a b ε δ u s η ζ)
  (R : IntegralDatum) (Y : HC.{0} ρ.pair) : Prop :=
  ∃ (o : Finset (Fin R.f)) (ho : o.card = R.odd.card)
    (p : VectorIndex u η ≃ Fin (R.c+R.d)) (T : PlaneOrder (R.withParity o ho) s ζ),
    InitialQuotient P hθ (R.withParity o ho) (z _ p T) (ABPTV.inCoordinates ρ Y)

/-- Salamanca-Riba and Vogan, Propositions 4.1(c), 4.2 and Theorem 4.3,
in a real orthogonal ideal. The discrete characters on the line factors
are chosen by the correspondence. Both coordinates of each plane, the
entire compact string and the real character of the selected fine module
are prescribed in the hypothesis. -/
def IntegralOrdinaryCorrespondence : Prop :=
  ∀ {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)],
  ε ≤ 1 → δ ≤ 1 →
  ∀ {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    [ρ : P.pairCoordinates.Presentation]
    (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    (D : CompactWeightData P)
    (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
    (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K],
    HasSignatureAction P → P.AdjointDefinedOverReal →
    (∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1) →
    D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD →
    D.HasKillingNorm →
    Nonempty (SpinTorus D (Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))) →
    ∀ (S : PlaneSigns a b ε δ)
      {u s η ζ : ℕ} (e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h))
      (z : Placements a b ε δ u s η ζ), SignatureOrder P hθ D hD S e z →
    ∀ (Y : HC.{0} ρ.pair) (τ : CompactType A) (R : IntegralDatum) (wt : Weight s),
      Simple Y → D.IsLowest (ABPTV.inCoordinates ρ Y).coaction τ →
      D.IsHighestWeight τ (integralRows e 0 wt) → 0 < R.f → R.HasShape wt u η ζ →
      ∀ (V : RestrictedModule (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
        (x : Fin a ⊕ Fin b → ℝ) (y : FullIndex a b ε δ → ℝ),
        V.IsMultiple (ABPTV.inCoordinates ρ Y) → IntegralProjectedPair S V x y →
        R.MatchedOn x y → QuotientAtParameter P hθ z R Y

#print axioms IntegralDatum.exponents_withParity
#check IntegralOrdinaryCorrespondence
end ClassicalFPP.SectionSix
