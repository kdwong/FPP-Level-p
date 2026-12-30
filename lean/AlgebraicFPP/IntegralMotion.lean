import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSectionThree
import AlgebraicFPP.OrthogonalHermitianZero
import AlgebraicFPP.OrientedFullCartan
import AlgebraicFPP.OrthogonalAction
import ClassicalFPP.SectionSixSelectedMoving
import ClassicalFPP.SectionSixWholeMoving
import ClassicalFPP.SectionSixMatchedSpectrum
import ClassicalFPP.SectionSixOddSplitFactor

/-! Motion of the retained exponents in Section 6 in the
coordinates of an arbitrary highest compact type. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open IntegralDatum ClassicalFPP.SectionThree

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

variable (s : PlaneSigns a b ε δ)

local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
variable {X : HC.{0} ρP.pair}

private theorem character_unique {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]
    {Y : HC.{0} ρP.pair} (hY : (ABPTV.inCoordinates ρP Y).IsIrreducible) (G : PositiveCartan (ℂ ⊗[ℝ] g))
    (x : Dual ℂ G.h) (Λ : G.DominantRealParameter)
    (hx : HasInfinitesimalCharacter Y.obj.lieAction (G.centralCharacter x))
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction Λ.centralCharacter) :
    G.centralCharacter x = G.centralCharacter Λ.val.val := by
  let : Nontrivial Y.obj.V := hY.1
  obtain ⟨w, hw⟩ := exists_ne (0 : Y.obj.V)
  ext a
  exact smul_left_injective ℂ hw ((hx a w).symm.trans (hΛ a w))

local notation "values" z => fun i ↦ ((e₁).repr z i).re

/-- Motion for a zero grading. Hermiticity gives the fixed zero
in odd split rank. -/
theorem integral_whole_motion {α : Weight a} {β : Weight b}
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (ν : Exponents (smallRow β (zeroLength α) ε δ) δ)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hzero : ∀ i, integralContents α β ε δ i = 0)
    (x : Dual ℂ Q.C.h) (hx : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter x))
    (hpar : RetainedSpectrum α β ε δ (retainedDatum hβ hdim ν) (values x))
    (hout : Λ.OutsideFPP) :
    ∃ I, (retainedDatum hβ hdim ν).Admissible I := by
  let R := retainedDatum hβ hdim ν
  let v : FullIndex a b ε δ → ℝ := values x
  obtain ⟨hd,hv,_⟩ := matched_spectrum hα hβ hε hδ hdim ν v hpar
  have hz : R.SplitZero := by
    apply split_zero_from_ambient hα hβ hε hδ hdim ν v hpar hzero
    intro he hd'
    obtain ⟨i, hi⟩ := signature_hermitian_zero (X := X) hθ C hD he hd' hX H hH Λ hχ x hx
    exact ⟨i, congrArg Complex.re (s.full_zero (basis₁) hi)⟩
  have hr : Set.range Q.C.rootSystem.root =
      compactRowCoordinateRoots (Fin ((retainedDatum hβ hdim ν).d % 2)) (e₁) := by
    rw [hd]
    exact oriented_full_roots P hθ D Q C hD s hε hδ
  have he := character_unique (Y := X) hX Q.C x Λ hx hχ
  have hc : integralContents α β ε δ = fun _ ↦ 0 := funext hzero
  rw [hc] at hv
  exact whole_moving_lines Q.C (e₁) R hr hz Λ x he hv hout

variable (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
local notation "ψ" => (I.selectedLevi h23).parameter + Q.rhoU

/-- Motion for the proper grading selected by Theorem 2.3. -/
theorem integral_selected_motion
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (R : IntegralDatum) (hd : R.d % 2 = (ε + δ) % 2) (hz : R.SplitZero)
    (c : FullIndex a b ε δ → ℝ) (hzero : ∀ z, c (.inr z) = 0)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = c (.inl i))
    (hc : R.InCoordinates c (values (ψ))) (hu : PositiveEstimates R.d c (values (ψ)))
    (hs : SingularizationAt X Q (ψ))
    (hi : ABPTV.GoodRangeIrreducibility P)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    ∃ S, R.Admissible S := by
  have he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin (R.d % 2)) (e₁) := by
    rw [hd]
    exact oriented_full_roots P hθ D Q C hD s hε hδ
  obtain ⟨α, _, hα⟩ := selected_simpleViolation I h23 Λ hχ hout
  have hm : Q.C.rootSystem.root α ∈ compactRowCoordinateRoots (Fin (R.d % 2)) (e₁) :=
    he ▸ Set.mem_range_self α
  let _ : Nonempty (FullIndex a b ε δ) := hm.2.elim (fun h ↦ ⟨h.2.choose⟩) (fun h ↦ ⟨h.choose⟩)
  apply hc.moving hz (hα.orthogonal (e₁) he) hu
  intro sep
  exact hno (ABPTV.orthogonal_action_separation X Q (ψ) (e₁) he c hc.nonneg
    (oriented_grading P hθ D Q C hD s c hzero hg)
    (oriented_cut P hθ D Q C hD s c hzero) I.irreducible hi hs sep)

end ClassicalFPP.SectionSix
