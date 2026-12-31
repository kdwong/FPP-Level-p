import AlgebraicFPP.OrthogonalProjectedAssertion

/-! The integral calculation on the orthogonal quotient in §6. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 990000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven SectionFour CompactFactor

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

variable (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (R : SpinTorus D (Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)))
  (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
local notation "r" => ABPTV.ambientPresentation P ha


/-- Integral rows on the quotient, including the projected constituent. -/
def HasIntegralProjectionImages [ρP : P.pairCoordinates.Presentation] : Prop :=
  ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (C : BottomLayerCartan D Q) (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (H : ABPTV.InvariantHermitianForm ρP X) (Λ : Q.C.DominantRealParameter),
    (ABPTV.inCoordinates ρP X).IsIrreducible → H.Nondegenerate →
    D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ →
    HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter →
    (¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) → Λ.OutsideFPP →
    ∀ (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
      (hα : Antitone α) (hβ : Antitone β),
      (D.IsHighestWeight μ (integralRows (s.basis (basis₀)) α β) →
        C.Dominant (fun _ ↦ True) (integralRows (s.basis (basis₀)) α β + (2 : ℂ) • D.rho) →
        IntegralProjectionSigns P hθ D Q C hD s hα hβ X μ Λ)

private theorem not_negative_at_identity {B V : Type} [CommRing B] [Bialgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [Nontrivial V] (d : TauCeti.Comodule ℂ B V) :
    ¬ ∀ v, atPoint (Bialgebra.counitAlgHom ℂ B) d v = -v := by
  intro h
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let := d
  have he : atPoint (Bialgebra.counitAlgHom ℂ B) d v = v := counit_component v
  have hz : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    exact (congrArg (v + ·) (he.symm.trans (h v))).trans (add_neg_cancel v)
  exact hv ((smul_eq_zero.mp hz).resolve_left (by norm_num))

variable [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]

include order hδ hpos in
/-- A full rotation acts as the identity on the orthogonal quotient.
Only the integral image assertion is required there. -/
theorem firstLevel_orthogonal_of_integral_images
    (K : ABPTV.CompactRealization A₀) (hr : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1) (hn : D.HasKillingNorm)
    (hp : HasSignatureAction P) (hu : UnitarySummandInputs)
    (hgood : ABPTV.GoodRangeIrreducibility (R := r) P)
    (hz : R.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A₀))
    (hs : HasIntegralProjectionImages (ρP := r) P hθ D hD) :
    ABPTV.FirstLevelAssertion ha D J := by
  let := ABPTV.ambientPresentation P ha
  refine firstLevel_orthogonal_projected P hθ D hD ha order hδ hpos R J K hr hk hn hp hu hgood ?_
  intro B _ _ Q _ C X μ H Λ hi hH hl hχ hno hout s α β hα hβ
  refine ⟨hs Q C X μ H Λ hi hH hl hχ hno hout s hα hβ, ?_⟩
  intro hg
  let : Nontrivial X.obj.V := hi.1
  unfold SpinTorus.Genuine at hg
  rw [hz] at hg
  exact (not_negative_at_identity (ABPTV.inCoordinates (r) X).coaction hg).elim

#print axioms firstLevel_orthogonal_of_integral_images

end ClassicalFPP.SectionSix
