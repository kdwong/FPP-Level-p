import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionSevenBottom
import ClassicalFPP.SectionSevenZero
import ClassicalFPP.SectionSixSelectedMoving
import ClassicalFPP.SectionSixWholeMoving
import ClassicalFPP.SectionSixOddSplitFactor

/-! The original ambient parameter when the content grading is
zero, and the shifted parameter of the Levi selected by Theorem 2.3
when the grading is nonzero. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1850000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSeven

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

open ClassicalFPP.SectionThree
variable {α : Weight a} {β : Weight b} {X : HC.{0} ρP.pair}

local notation "deg" => (ε + δ) % 2
local notation "values" z => fun i ↦ ((basis₁).repr z i).re
local notation "residual" z => lines (deg) (contents α β ε δ) (values z)

private theorem split_of_zero (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hα : Antitone α) (hβ : Antitone β) (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hz : ∀ i, contents α β ε δ i = 0)
    (x : Dual ℂ Q.C.h) (hx : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter x)) :
    (residual x).SplitZero := by
  refine lines_split (v := values x) hα hβ hε hδ ?_
  intro he hd
  exact Exists.imp (fun i hi ↦ ⟨hz i, congrArg Complex.re hi⟩)
    (signature_odd_hermitian_zero (X := X) hθ C hD he hd h24 hX H hH Λ hχ x hx)

private theorem motion_at_zero {g' J : Type} [LieRing g'] [LieAlgebra ℝ g']
    [FiniteDimensional ℝ g'] [IsKilling ℂ (ℂ ⊗[ℝ] g')] [Fintype J] [DecidableEq J]
    (G : PositiveCartan (ℂ ⊗[ℝ] g')) (e : Basis J ℂ (Dual ℂ G.h))
    (d : ℕ) (hd : d ≤ 1) (c : J → ℝ) (hc : ∀ i, c i = 0)
    (hr : Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin d) e)
    (Λ : G.DominantRealParameter)
    (hs : (lines d c (fun i ↦ (e.repr Λ.val.val i).re)).SplitZero)
    (hout : Λ.OutsideFPP) :
    let R := lines d c (fun i ↦ (e.repr Λ.val.val i).re)
    ∃ I, LineMotion R.d R.x I := by
  intro R
  have he : Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin (R.d % 2)) e := by
    change Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin (d % 2)) e
    rwa [Nat.mod_eq_of_lt (by omega : d < 2)]
  have hv : R.InCoordinates c (fun i ↦ (e.repr Λ.val.val i).re) :=
    lines_coordinates hd (fun i ↦ (hc i).ge)
  rw [show c = fun _ ↦ 0 from funext hc] at hv
  exact Exists.imp (fun I hI ↦ line_motion (D := R) (I := I) rfl hI)
    (whole_moving_lines G e R he hs Λ Λ.val.val rfl hv hout)

/-- If the entire grading vanishes, the real coordinates of the
dominant infinitesimal character itself give a deformation of
the residual principal series. -/
theorem whole_motion (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hα : Antitone α) (hβ : Antitone β) (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hz : ∀ i, contents α β ε δ i = 0) (hout : Λ.OutsideFPP) :
    let R := residual Λ.val.val
    ∃ I, LineMotion R.d R.x I := by
  exact motion_at_zero Q.C (basis₁) (deg) (by omega) (contents α β ε δ) hz
    (signature_original_full_root_range P hθ D Q C hD hε hδ) Λ
    (split_of_zero P hθ D Q C hD hε hδ hα hβ hX H hH Λ hχ h24 hz Λ.val.val hχ) hout

variable (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
local notation "ψ" => (I.selectedLevi h23).parameter + Q.rhoU

/-- At the proper content parabolic one obtains a spectral violation
on the selected Levi, no separation by a good-range interval, and
the necessary zero coordinate on its odd split factor. -/
theorem selected_constraints (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hg : ∀ i, ((basis₀) i C.compactGrading).re = contents α β ε δ (.inl i))
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hstage : SingularizationAt X Q (ψ))
    (hgood : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation], GoodRangeInductionIrreducibilityStatement Q')
    (hsplit : let R := residual (ψ)
      R.d = 0 → R.c % 2 = 1 → R.OddSplitFactor
        (Q.leviPairConjugation C.realAdjoint) (I.selectedLevi h23).inducing)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    Nonempty (FullIndex a b ε δ) ∧ (residual (ψ)).SplitZero ∧
      IntegralDatum.Violation (deg) (values (ψ)) ∧
      ¬ IntegralDatum.Separated (contents α β ε δ) (values (ψ)) := by
  have he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin ((deg) % 2)) (basis₁) := by
    rw [Nat.mod_mod]
    exact signature_original_full_root_range P hθ D Q C hD hε hδ
  obtain ⟨r, _, h⟩ := selected_simpleViolation I h23 Λ hχ hout
  have hm : Q.C.rootSystem.root r ∈ compactRowCoordinateRoots (Fin ((deg) % 2)) (basis₁) :=
    he ▸ Set.mem_range_self r
  have hne : Nonempty (FullIndex a b ε δ) :=
    hm.2.elim (fun t ↦ ⟨t.2.choose⟩) (fun t ↦ ⟨t.choose⟩)
  refine ⟨hne, selected_split_zero I h23 H hH _ hsplit, h.orthogonal (basis₁) he, ?_⟩
  intro sep
  exact hno (realization_of_separation (basis₁) he (ψ) (contents α β ε δ)
    (contents_nonneg α β ε δ) (spin_grading_coordinates P hθ D Q C hD hg)
    (signature_cut_grading (Fin ε) (Fin a) (Fin δ) (Fin b)
      P hθ D Q C hD (contents α β ε δ) (fun _ ↦ rfl))
    I.irreducible hstage hgood sep).2

end ClassicalFPP.SectionSeven
