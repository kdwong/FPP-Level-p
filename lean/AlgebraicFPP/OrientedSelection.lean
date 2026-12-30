import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSectionThree
import AlgebraicFPP.RelativeStages
import AlgebraicFPP.FineZero
import AlgebraicFPP.OrthogonalHermitianZero
import AlgebraicFPP.OrientedFullCartan
import AlgebraicFPP.OrthogonalAction
import ClassicalFPP.SectionSevenSelection

/-! Spectral inequalities in either orientation. Restrictions of
the compact grading and of every cut to the original Cartan give
the signs of the roots required by the separation argument. -/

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

variable (s : PlaneSigns a b ε δ)

local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
open private ClassicalFPP.SectionSeven.motion_at_zero from ClassicalFPP.SectionSevenSelection

open ClassicalFPP.SectionThree
variable {α : Weight a} {β : Weight b} {X : HC.{0} ρP.pair}

local notation "deg" => (ε + δ) % 2
local notation "values" z => fun i ↦ ((e₁).repr z i).re
local notation "residual" z => lines (deg) (contents α β ε δ) (values z)

private theorem oriented_split_of_zero (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hα : Antitone α) (hβ : Antitone β) (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hz : ∀ i, contents α β ε δ i = 0)
    (x : Dual ℂ Q.C.h) (hx : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter x)) :
    (residual x).SplitZero := by
  refine lines_split (v := values x) hα hβ hε hδ ?_
  intro he hd
  exact Exists.imp (fun i hi ↦ ⟨hz i, congrArg Complex.re (s.full_zero (basis₁) hi)⟩)
    (signature_hermitian_zero (X := X) hθ C hD he hd hX H hH Λ hχ x hx)

/-- If the entire grading vanishes, the real coordinates of the
dominant infinitesimal character itself give a deformation of
the residual principal series. -/
theorem oriented_whole_motion (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hα : Antitone α) (hβ : Antitone β) (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hz : ∀ i, contents α β ε δ i = 0) (hout : Λ.OutsideFPP) :
    let R := residual Λ.val.val
    ∃ I, LineMotion R.d R.x I := by
  exact ClassicalFPP.SectionSeven.motion_at_zero Q.C (e₁) (deg) (by omega) (contents α β ε δ) hz
    (oriented_full_roots P hθ D Q C hD s hε hδ) Λ
    (oriented_split_of_zero P hθ D Q C hD s hε hδ hα hβ hX H hH Λ hχ hz Λ.val.val hχ) hout

variable (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
local notation "ψ" => C.fineParameter I h23

private theorem oriented_theta_zero (ht : ε = 1) (hb : δ = 1)
    (x : Dual ℂ Q.C.h) (hx : Q.C.centralCharacter (x.comp C.thetaCartan) =
      Q.C.centralCharacter x) : ∃ i, (e₁).repr x i = 0 := by
  obtain ⟨i,hi⟩ := signature_theta_zero hθ C hD ht hb x hx
  exact ⟨i,s.full_zero (basis₁) hi⟩

private theorem oriented_selected_zero (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hα : Antitone α) (hβ : Antitone β)
    (hg : ∀ i, ((e₁) i Q.grading).re = contents α β ε δ i)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    (residual (ψ)).SplitZero := by
  refine lines_split (v := values (ψ)) hα hβ hε hδ ?_
  intro ht hb
  have hC := signature_stableCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD
  have hz : ∃ i, contents α β ε δ i = 0 := ⟨.inr (⟨0,by omega⟩,⟨0,by omega⟩),rfl⟩
  exact C.fine_zero_grade I h23 hC (e₁) (oriented_full_roots P hθ D Q C hD s hε hδ)
    (oriented_theta_zero P hθ D Q C hD s ht hb) (contents α β ε δ)
    (contents_nonneg α β ε δ) hg hz H hH Λ hχ

/-- At the proper content parabolic one obtains a spectral violation
on the selected Levi, no separation by a good-range interval, and
the necessary zero coordinate on its odd split factor. -/
theorem oriented_selected_constraints
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hα : Antitone α) (hβ : Antitone β)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = contents α β ε δ (.inl i))
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    Nonempty (FullIndex a b ε δ) ∧ (residual (ψ)).SplitZero ∧
      IntegralDatum.Violation (deg) (values (ψ)) ∧
      ¬ IntegralDatum.Separated (contents α β ε δ) (values (ψ)) := by
  have he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin ((deg) % 2)) (e₁) := by
    rw [Nat.mod_mod]
    exact oriented_full_roots P hθ D Q C hD s hε hδ
  obtain ⟨r, _, h⟩ := character_simpleViolation Q.C Λ (ψ)
    (C.fine_character_equality I h23 Λ hχ) hout
  have hm : Q.C.rootSystem.root r ∈ compactRowCoordinateRoots (Fin ((deg) % 2)) (e₁) :=
    he ▸ Set.mem_range_self r
  have hne : Nonempty (FullIndex a b ε δ) :=
    hm.2.elim (fun t ↦ ⟨t.2.choose⟩) (fun t ↦ ⟨t.choose⟩)
  have hgrade := oriented_grading P hθ D Q C hD s (contents α β ε δ) (fun _ ↦ rfl) hg
  refine ⟨hne, oriented_selected_zero P hθ D Q C hD s I h23 hε hδ hα hβ hgrade H hH Λ hχ,
    h.orthogonal (e₁) he, ?_⟩
  intro sep
  exact hno (ABPTV.orthogonal_action_separation X Q (ψ) (e₁) he (contents α β ε δ)
    (contents_nonneg α β ε δ) hgrade
    (oriented_cut P hθ D Q C hD s (contents α β ε δ) (fun _ ↦ rfl))
    I.irreducible hgood (C.outerStages I h23) sep)

end ClassicalFPP.SectionSeven
