import AlgebraicFPP.OrthogonalResidualImages
import AlgebraicFPP.SpinResidualObstruction

/-! A necessary condition for the universal projection requirement in Sections 6 and 7. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 3200
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven SectionFour CompactFactor ABPTV

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
variable [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [Nontrivial (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "E" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
local notation "ρ₀" => ambientPresentation P K.linearlyReductive
local notation "e" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD

variable (R : SpinTorus D (Basis.ofEquivFun
    (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))) {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (X : HC.{0} (ambientPresentation P K.linearlyReductive).pair) (μ : CompactType A) (s : PlaneSigns a b ε δ)
  {α : Weight a} {β : Weight b}

local notation "f" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD
local notation "w" => integralRows (s.basis (e)) α β
local notation "y" => integralContentWeight (s.basis (e)) α β ε δ

/-- The integral conclusion of the proposed universal statement contradicts
the shared nonidentity full rotation in the indicated residual situation.
The representation-theoretic hypotheses are displayed separately. -/
theorem incompatible_with_isolated_axis (order : ε ≤ δ) (hδ : δ ≤ 1)
    (hα : Antitone α) (hβ : Antitone β)
    (hr : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (hs : HasSignatureAction P)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hn : D.HasKillingNorm)
    (hz : R.z ≠ Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A))
    (H : InvariantHermitianForm (ρ₀) X) (Λ : Q.C.DominantRealParameter)
    (hi : letI := (ρ₀); (inCoordinates (ρ₀) X).IsIrreducible)
    (hH : H.Nondegenerate)
    (hlow : letI := (ρ₀); D.IsLowest (inCoordinates (ρ₀) X).coaction μ)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hno : ¬ HasProperWeaklyGoodRangeRealization (ρ₀) X) (hout : Λ.OutsideFPP)
    (hw : D.IsHighestWeight μ (w)) (hd : C.Dominant (fun _ ↦ True) ((w) + (2 : ℂ) • D.rho))
    (hnz : ¬ ∀ i, integralContents α β ε δ i = 0)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (i : Fin a) (hi₀ : i.val < a - zeroLength α)
    (j : Fin (retainedRank β (zeroLength α) ε δ))
    (ha : IsolatedAxis (ρ := (ρ₀)) D X μ (w)
      ((E) (.inr (tailIndex (retained_le β (zeroLength α) ε δ) j))))
    (ψ : Dual ℂ Q.C.h)
    (hψ : letI := (ρ₀); C.SelectedAtProjection X (theorem23 P) μ (w) (y) ψ)
    (ν : Exponents (smallRow β (zeroLength α) ε δ) δ)
    (hv : RetainedSpectrum α β ε δ (retainedDatum hβ hdim ν)
      (fun k ↦ ((s.fullBasis (f)).repr ψ k).re))
    (hm : ∃ T, (retainedDatum hβ hdim ν).Admissible T) :
    ¬ OrthogonalResidualImages := by
  intro h
  let : P.pairCoordinates.Presentation := (ρ₀)
  have hp : HasProjectionImages (ρP := (ρ₀)) P hθ D hD R K := h (a := a) (b := b) order hδ
    P K hr hk hs hθ D hD hpos hn R
  have ho := (hp Q C X μ H Λ hi hH hlow hχ hno hout s hα hβ).1 hw hd
  rw [IntegralProjectionSigns,if_neg hnz] at ho
  have hos := ho ψ hψ
  rw [IntegralCartan.OrderedSigns,dif_pos hdim] at hos
  obtain ⟨o,hcard,d⟩ := hos ν hv hm
  exact d.obstruction R s hz i hi₀ j ha

#print axioms incompatible_with_isolated_axis
end ClassicalFPP.SectionSix
