import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralStandardReferences
import AlgebraicFPP.IntegralTemperedFaces

/-! Ordinary induction on the flags of Lemma 6.3. We keep the
choice of compact coefficient basis in the standard integral formula. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 3000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven SectionSeven.SignedOrder SectionSeven.Axes OrdinaryGrading OrdinaryInduction
open OrdinaryGrading.OrthogonalAxes OrdinaryGrading.RowRotation
open SectionFour SectionFour.RealPlane WithConv RationalComodule
open IntegralDatum Langlands.LinearAlgebraicGroups
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A proposition about one ordinary induction with a fixed compact picture. -/
abbrev FlagAssertion :=
  ∀ {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    {P : CartanPair A g} [P.pairCoordinates.Presentation]
    {J : Type} [Fintype J] [DecidableEq J] {R : IntegralDatum}
    (W : BlockAxes P R J) (a : Grade R.blockNumber) (K : ABPTV.CompactRealization A)
    [_pr : (splitLevi P (W.F.H a.val)).Presentation]
    (_D : PlaneFlags P (splitLevi P (W.F.H a.val)) (Fin R.blockNumber → ℂ) R.blockNumber)
    (Z : Representations.{0} (splitLevi P (W.F.H a.val)))
    (_E : CompactWeightData P) (_α : Representation ℂ K.K R.LargeSpace)
    (_ρ : Representation ℂ K.K R.SmallSpace), Prop

/-- Quantification over the ordinary parabolics in the two possible orders
of the compact rows. The Lie, compact and split actions of the inducing
representation are fixed before applying an assertion. -/
def OnDiscreteFlags (statement : FlagAssertion) : Prop :=
  ∀ {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)],
  ε ≤ 1 → δ ≤ 1 →
  ∀ {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    [_ρ : P.pairCoordinates.Presentation]
    (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    (E : CompactWeightData P)
    (hD : E.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
    (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K],
    HasSignatureAction P → P.AdjointDefinedOverReal →
    (∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1) →
    E.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P E hθ hD →
    E.HasKillingNorm →
    Nonempty (SpinTorus E (Module.Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P E hθ hD))) →
  ∀ {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b))
      (R.c+R.d) R.c)
    (M : LineAxes P hθ f) (hf : 0 < R.f) (d : Actions P f)
    (a : Grade R.blockNumber), (∀ i, 0 < a.val i) → Function.Injective a.val →
      (∀ i j, R.exponents i < R.exponents j → a.val i < a.val j) →
    let W := M.blocks hf
    let L := splitLevi P (W.F.H a.val)
    ∀ [_pr : L.Presentation] (D : PlaneFlags P L (Fin R.blockNumber → ℂ) R.blockNumber),
      (∀ b, IsFlag P (rationalStabilizerRestriction P.adjoint (W.F.H a.val))
        (W.F.H b.val) (D.flag b)) →
      (∀ b X, (D.split b).projection X = (W.dual a).coordinates X.val) →
      ∀ Z : Representations.{0} L, Z.IsIrreducible → FiniteTypeMultiplicities Z.coaction →
        M.IsDiscreteDatum hf d a Z → statement W a K D Z E (d.first K) (d.second K)

def unitaryOnFaces : FlagAssertion := by
  intro A g _ _ _ _ _ _ _ _ P _ J _ _ R W a K pr D Z E α ρ
  exact W.TemperedOnFaces a D Z

def ordinaryIntegrals : FlagAssertion := by
  intro A g _ _ _ _ _ _ _ _ P _ J _ _ R W a K pr D Z E α ρ
  exact ∃ w : Basis (Fin R.r → Bool × ℕ) ℂ Z.V, W.NormalizedOnFlags a K D Z E α ρ w

theorem integral_on_flags :
  ∀ {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    {P : CartanPair A g} [P.pairCoordinates.Presentation]
    {J : Type} [Fintype J] [DecidableEq J] {R : IntegralDatum}
    (W : BlockAxes P R J) (a : Grade R.blockNumber) (K : ABPTV.CompactRealization A)
    [pr : (splitLevi P (W.F.H a.val)).Presentation]
    (D : PlaneFlags P (splitLevi P (W.F.H a.val)) (Fin R.blockNumber → ℂ) R.blockNumber)
    (Z : Representations.{0} (splitLevi P (W.F.H a.val)))
    (E : CompactWeightData P) (α : Representation ℂ K.K R.LargeSpace)
    (ρ : Representation ℂ K.K R.SmallSpace),
      unitaryOnFaces W a K D Z E α ρ → ordinaryIntegrals W a K D Z E α ρ →
      ∃ w : Basis (Fin R.r → Bool × ℕ) ℂ Z.V, W.IntegralFormula a K D Z E α ρ w := by
  intro A g _ _ _ _ _ _ _ _ P _ J _ _ R W a K pr D Z E α ρ hu hi
  exact hi.elim fun w h ↦
    ⟨w, BlockAxes.NormalizedOnFlags.integral W a K D Z E α ρ (w := w) hu h⟩

attribute [local irreducible] unitaryOnFaces ordinaryIntegrals
  BlockAxes.TemperedOnFaces BlockAxes.NormalizedOnFlags BlockAxes.IntegralFormula
set_option maxHeartbeats 105000 in
theorem standard_intertwiners_of_discrete_flags (u : OnDiscreteFlags unitaryOnFaces)
    (i : OnDiscreteFlags ordinaryIntegrals) : IntegralStandardIntertwiners := by
  intro a b ε δ he₁ hd₁ hε hδ A cA hA tA fin sem kill P ρ hθ E hE K pre hp hr hc ho hn ht
  intro R f M hf d a₀ ha hi he W L pr D hD hχ Z hz hh hd
  exact @integral_on_flags A _ cA hA _ _ fin sem kill tA P ρ _ _ _ R W a₀ K pr D Z E (d.first K) (d.second K)
    (@u a b ε δ he₁ hd₁ hε hδ A cA hA tA fin sem kill P ρ hθ E hE K pre
      hp hr hc ho hn ht R f M hf d a₀ ha hi he pr D hD hχ Z hz hh hd)
    (@i a b ε δ he₁ hd₁ hε hδ A cA hA tA fin sem kill P ρ hθ E hE K pre
      hp hr hc ho hn ht R f M hf d a₀ ha hi he pr D hD hχ Z hz hh hd)

#print axioms standard_intertwiners_of_discrete_flags
end ClassicalFPP.SectionSix
