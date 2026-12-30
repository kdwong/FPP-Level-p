import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionSixCutGrading
import ClassicalFPP.SectionSixCutInduction
import ClassicalFPP.SectionSixMovingLines

/-! Ordinary and terminal violations for the parameter selected by Theorem 2.3. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionThree
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open IntegralDatum
variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)

local notation "Idx" => (Fin a ⊕ Fin b) ⊕ Fin ε × Fin δ
local notation "e" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "ψ" => (I.selectedLevi h23).parameter + Q.rhoU
local notation "v" => fun i : Idx ↦ ((e).repr (ψ) i).re

/-- The ordinary gap and both terminal cases yield precisely the hypotheses
of Proposition 6.4 on the retained factor. Neither an ordering of the
selected parameter nor a choice of its Weyl translate is required. -/
theorem selected_moving_lines (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (R : IntegralDatum) (hd : R.d % 2 = (ε + δ) % 2) (hz : R.SplitZero)
    (c : Idx → ℝ) (hzero : ∀ z, c (.inr z) = 0)
    (hg : ∀ i, ((e) i Q.grading).re = c i)
    (hc : R.InCoordinates c (v)) (hu : PositiveEstimates R.d c (v))
    (hs : SingularizationAt X Q (ψ))
    (hi : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation], GoodRangeInductionIrreducibilityStatement Q')
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    ∃ S, R.Admissible S := by
  have he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin (R.d % 2)) (e) := by
    rw [hd]
    exact signature_original_full_root_range P hθ D Q C hD hε hδ
  obtain ⟨α, pos, hα⟩ := selected_simpleViolation I h23 Λ hχ hout
  have hm : Q.C.rootSystem.root α ∈ compactRowCoordinateRoots (Fin (R.d % 2)) (e) :=
    he ▸ Set.mem_range_self α
  let _ : Nonempty Idx := hm.2.elim (fun h ↦ ⟨h.2.choose⟩) (fun h ↦ ⟨h.choose⟩)
  apply hc.moving hz (hα.orthogonal (e) he) hu
  intro sep
  exact hno (realization_of_separation (e) he (ψ) c hc.nonneg hg
    (signature_cut_grading (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD c hzero)
    I.irreducible hs hi sep).2

end ClassicalFPP.SectionSix
