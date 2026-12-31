import AlgebraicFPP.OrthogonalProjectedAssertion
import AlgebraicFPP.OrthogonalProjectionImages
import AlgebraicFPP.SpinQuotient

/-! The integral case of §6 is treated on the quotient. Only the genuine
case of §7 needs a projection-image hypothesis on the double cover. -/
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


variable (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]

/-- The second conjunct of the proposed projection-image requirement. -/
def HasGenuineProjectionImages [ρP : P.pairCoordinates.Presentation] : Prop :=
  ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (C : BottomLayerCartan D Q) (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (H : ABPTV.InvariantHermitianForm ρP X) (Λ : Q.C.DominantRealParameter),
    (ABPTV.inCoordinates ρP X).IsIrreducible → H.Nondegenerate →
    D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ →
    HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter →
    (¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) → Λ.OutsideFPP →
    ∀ (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
      (_hα : Antitone α) (_hβ : Antitone β),
      R.Genuine X → D.IsHighestWeight μ (spinRows (s.basis (basis₀)) α β) →
        C.Dominant (fun _ ↦ True) (spinRows (s.basis (basis₀)) α β + (2 : ℂ) • D.rho) →
        SpinProjectionImages P hθ D Q C hD K s α β X μ Λ

variable [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]

include order hδ hpos in
theorem genuine_of_projection_images
    (hr : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1) (hn : D.HasKillingNorm)
    (hp : HasSignatureAction P) (hu : UnitarySummandInputs)
    (hgood : ABPTV.GoodRangeIrreducibility (R := r) P)
    (hs : HasGenuineProjectionImages (ρP := r) P hθ D hD R K) :
    ABPTV.GenuineAssertion (ρP := r) R.z D J := by
  let := ABPTV.ambientPresentation P ha
  obtain ⟨Z,Q,_,⟨C⟩⟩ := D.fundamental_bottom hn hk hr
  let : Q.ambientPair.Presentation := ABPTV.leviGroupPresentation Q C.levi_isLinearlyReductive
  intro X H Λ hX hg hH hχ hno hout
  let : Nontrivial X.obj.V := hX.1
  obtain ⟨μ,hlow⟩ := D.exists_lowest (ABPTV.inCoordinates (r) X).coaction
  obtain ⟨s,α,β,hα,hβ,hμ⟩ := genuine_rows P hθ D Q C hD (order.trans hδ) hδ hpos R hg hlow.1
  have hrw : RealRows (s.basis (basis₀)) := s.real (signature_real_rows P hθ D hD)
  obtain ⟨B,_,_,Q',T,C',hdom⟩ :=
    C.exists_dominant_shift hμ (real_shiftedRows (s.basis (basis₀)) hrw C (fun i ↦ α i) (fun j ↦ β j))
  let := T
  obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter Q'.C Λ
  have hc : HasInfinitesimalCharacter X.obj.lieAction ν.centralCharacter := by
    rw [hν]; exact hχ
  have ho := (PositiveCartan.outside_iff_of_same_character hν).mpr hout
  exact indefinite_of_spin_projection P hθ D Q' C' hD order hδ hpos hX hlow s
    K hp hu hα hβ hμ H hH ν hc hgood (fun _ ↦ hdom)
    (projection_signs_of_images P hθ D Q' C' hD K hpos s hp hn R
      (order.trans hδ) hδ hα hβ ((ABPTV.inCoordinates_simple (r) X).mpr hX)
      hlow.1 hμ ν hc (hs Q' C' X μ H ν hX hH hlow hc hno ho s hα hβ hg hμ hdom)) hno ho

end ClassicalFPP.SectionSix

namespace ClassicalFPP.ABPTV.Inflation
open SectionTen SectionSeven WithConv

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  {B₀ : Type} [CommRing B₀] [HopfAlgebra ℝ B₀]
  (p : Inflation A₀ B₀) (D : CompactWeightData P)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B₀))
  (q : CentralQuotient (p.compact ha hb P))

variable (hθ : (p.upstairs P).theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (hD : (p.weights D).h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) (p.upstairs P))
  (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : (p.weights D).positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) (p.upstairs P) (p.weights D) hθ hD)
  (R : SpinTorus (p.weights D) (Basis.ofEquivFun
    (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) (p.upstairs P) (p.weights D) hθ hD)))
  (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))

variable [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]

include q order hδ hpos in
/-- Reduction by Lemma 10.1 before applying the integral calculation. -/
theorem firstLevel_spin_iff_of_genuine_images
    (K : ABPTV.CompactRealization B₀)
    [PreconnectedSpace K.K]
    (hz : toConv (R.z.comp p.pullℂ.toAlgHom) = 1)
    (hk : ∀ k : WithConv ((ℂ ⊗[ℝ] B₀) →ₐ[ℂ] ℂ),
      toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 → k = 1 ∨ k = toConv R.z)
    (hgood : GoodRangeIrreducibility (R := ambientPresentation (p.upstairs P) hb) (p.upstairs P))
    (hr : (p.upstairs P).AdjointDefinedOverReal)
    (hconn : ∀ x : ℂ ⊗[ℝ] B₀, x*x = x → x = 0 ∨ x = 1)
    (hn : (p.weights D).HasKillingNorm)
    (hp : HasSignatureAction (p.upstairs P)) (hu : UnitarySummandInputs)
    (hs : HasGenuineProjectionImages (ρP := ambientPresentation (p.upstairs P) hb)
      (p.upstairs P) hθ (p.weights D) hD R K) :
    FirstLevelAssertion hb (p.weights D) J ↔ FirstLevelAssertion ha D J := by
  have h := genuine_of_projection_images (p.upstairs P) hθ (p.weights D) hD hb order hδ
    hpos R J K hr hconn hn hp hu hgood hs
  exact (p.firstLevel_double_cover (P := P) (ρP := ambientPresentation P ha) ha hb q K R.z hz hk D J).trans
    (and_iff_left h)

#print axioms firstLevel_spin_iff_of_genuine_images

end ClassicalFPP.ABPTV.Inflation
