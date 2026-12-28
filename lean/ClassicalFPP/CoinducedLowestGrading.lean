import ClassicalFPP.NormalizedCoinducedGradingCoordinates
import ClassicalFPP.RationalScalarCoordinates
import ClassicalFPP.OppositeInducedBottomGrading
import ClassicalFPP.NormalizedOppositeHermitianFactorization

noncomputable section

set_option quotPrecheck false

open CategoryTheory TauCeti.Comodule WithConv Langlands.RealCoveringGroups LieAlgebra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => Q.normalizedLevi Z
private abbrev normalizedObject : Representations.{u} Q.ambientPair := Q.normalizedCoinduced.{u, u, u} Z
private abbrev normalizedCounit : (normalizedObject Q Z).V →ₗ[ℂ] Z.V :=
  Q.normalizedCoinductionCounit Z

local notation "X" => normalizedObject Q Z
local notation "I" => Q.oppositeInducedPair (L)
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic ((L).action.comp Q.oppositeLeviProjection)
local notation "ε" => normalizedCounit Q Z
local notation "f" => Representations.linearMap (Q.normalizedOppositeToCoinduced Z)

theorem normalizedOppositeGenerator_grading (s : ℂ)
    (hs : ∀ v, (L).action Q.gradingInLevi v = s • v) (v : Z.V) :
    (I).action (Q.grading : 𝔤) (j v) = s • j v := by
  change (L).V at v
  obtain ⟨J, deg, E, h₀, _, hj, hd⟩ := Q.exists_oppositeInducedGrading (L).action s hs
  apply E.injective
  apply Finsupp.ext
  intro a
  change E (UniversalEnvelopingAlgebra.ι ℂ (Q.grading : 𝔤) • j v) a = _
  rw [hd, map_smul, hj, Finsupp.smul_apply]
  by_cases ha : a = 0
  · simp [ha, h₀]
  · simp [Finsupp.single_eq_of_ne ha]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation identifies the lowest graded part of the rational coinduced
module with the normalized inducing module. In this grading its vectors
are precisely the images of inducing generators under the comparison. -/
theorem normalizedCoinduced_lowest_grading
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : Q.ambientPair.inclusion t = (Q.grading : 𝔤))
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v) :
    letI : TauCeti.Comodule ℂ B (X).V := (X).coaction
    let A : Module.End ℂ (X).V := coactComponent (tangentFunctional B t)
    (⨆ a : ℂ, A.eigenspace a) = ⊤ ∧
    (∀ a : ℂ, a.re < s.re → A.eigenspace a = ⊥) ∧
    ∀ a : ℂ, a.re ≤ s.re → ∀ v ∈ A.eigenspace a, f (j (ε v)) = v := by
  let _ : TauCeti.Comodule ℂ B (X).V := (X).coaction
  let A : Module.End ℂ (X).V := coactComponent (tangentFunctional B t)
  have hA : (X).action (Q.grading : 𝔤) = A := ht ▸ (X).differential t
  obtain ⟨J, w, F, hF, hnil, hpos, hε, hact⟩ :=
    Q.exists_normalizedCoinduced_grading_coordinates Z s hs
  have hd (v : (X).V) (i : List J) : F (A v) i = w i • F v i := by
    rw [← hA]
    exact hact v i
  have hvanish (a : ℂ) (v : (X).V) (hv : v ∈ A.eigenspace a) (i : List J)
      (hi : w i ≠ a) : F v i = 0 := by
    have h := hd v i
    rw [Module.End.mem_eigenspace_iff.mp hv, map_smul, Pi.smul_apply] at h
    exact (smul_eq_zero.mp (by rw [sub_smul, h, sub_self] :
      (a - w i) • F v i = 0)).resolve_left (sub_ne_zero.mpr hi.symm)
  refine ⟨eigenspaces_eq_top_of_scalar_coordinates t F hF w hd, ?_, ?_⟩
  · intro a ha
    apply eq_bot_iff.mpr
    intro v hv
    apply (Submodule.mem_bot ℂ).mpr
    apply hF
    rw [map_zero]
    funext i
    apply hvanish a v hv i
    intro heq
    cases i with
    | nil =>
      have he := congrArg Complex.re (hnil.symm.trans heq)
      linarith
    | cons i is =>
      have he := congrArg Complex.re heq
      linarith [hpos (i :: is) (List.cons_ne_nil _ _)]
  · intro a ha v hv
    have hir (z : Z.V) : f (j z) ∈ A.eigenspace s := by
      apply Module.End.mem_eigenspace_iff.mpr
      rw [← hA]
      have h := (morphism_intertwines (Q.normalizedOppositeToCoinduced Z)).1 (Q.grading : 𝔤) (j z)
      change f ((I).action (Q.grading : 𝔤) (j z)) = (X).action (Q.grading : 𝔤) (f (j z)) at h
      rw [← h, Q.normalizedOppositeGenerator_grading Z s hs, map_smul]
    apply hF
    funext i
    cases i with
    | nil =>
      rw [hε, hε]
      exact (LinearMap.congr_fun (Q.normalizedOppositeToCoinduced_counit Z) (j (ε v))).trans
        (Q.comparisonCounit_generator (L) (ε v))
    | cons i is =>
      have hlt := hpos (i :: is) (List.cons_ne_nil _ _)
      rw [hvanish s _ (hir _) _ (ne_of_gt (show (w (i :: is)).re > s.re from hlt) ∘
        congrArg Complex.re), hvanish a v hv _]
      exact ne_of_gt (lt_of_le_of_lt ha hlt) ∘ congrArg Complex.re

end ClassicalFPP.ProperThetaStableParabolic
