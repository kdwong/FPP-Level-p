import ClassicalFPP.RationalCoinducedInfinitesimalCharacter
import ClassicalFPP.RightCohomologicalFunctor
import ClassicalFPP.OppositeInducedGrading
import ClassicalFPP.EnvelopingCoinducedGrading
import ClassicalFPP.SpectralPartEigenbasis

noncomputable section

set_option quotPrecheck false

open Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
private abbrev normalizedObject : Representations.{u} Q.ambientPair := Q.normalizedCoinduced.{u, u, u} Z

local notation "X" => normalizedObject Q Z
local notation "d" => (Q.normalizedParabolic Z).action
local notation "D" => EnvelopingCoinduction.action Q.q d
local notation "e" => EnvelopingCoinduction.counit Q.q d
local notation "E" => RationalCoinduction.toEnveloping Q.q (Q.normalizedParabolic Z) Q.ambient_preservesBracket

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on opposite-nilradical monomials separates the normalized
rational coinduction. The empty monomial is the coinduction counit, and all
other coordinates have grading strictly above the normalized inducing scalar. -/
theorem exists_normalizedCoinduced_grading_coordinates
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v) :
    let ε : (X).V →ₗ[ℂ] Z.V := Q.normalizedCoinductionCounit.{u} Z
    ∃ (J : Type u) (w : List J → ℂ) (F : (X).V →ₗ[ℂ] (List J → Z.V)),
      Function.Injective F ∧ w [] = s ∧ (∀ a ≠ [], s.re < (w a).re) ∧
        (∀ v : (X).V, F v [] = ε v) ∧
        ∀ (v : (X).V) a, F ((X).action (Q.grading : 𝔤) v) a = w a • F v a := by
  let N := Q.oppositeRadical.toSubmodule
  obtain ⟨J, b, wt, hb⟩ := LieCochain.exists_eigenbasis_of_spectral_part Q.gradingAction
    {z : ℂ | z.re < 0} N Q.oppositeRadical_eq_gradingPart
  let T : Q.q := LieSubalgebra.inclusion Q.levi_le_parabolic Q.gradingInLevi
  have hT (v : Z.V) : d T v = s • v := by
    change (Q.normalizedLevi Z).action (Q.projection T) v = _
    rw [Q.projection_levis]
    exact hs v
  obtain ⟨F, hF, hnil, hwt⟩ := EnvelopingCoinduction.exists_grading_coordinates
    Q.q d Q.isCompl_parabolic_oppositeRadical.symm b wt T (fun j ↦ (hb j).2) s hT
  let w (a : List J) := s - (a.map wt).sum
  refine ⟨J, w, F.comp E,
    hF.comp (RationalCoinduction.toEnveloping_injective Q.q (Q.normalizedParabolic Z)
      Q.ambient_preservesBracket), by simp [w], ?_, ?_, ?_⟩
  · intro a ha
    have hsum (a : List J) : ((a.map wt).sum).re ≤ 0 := by
      induction a with
      | nil => simp
      | cons j a ha =>
        rw [List.map_cons, List.sum_cons, Complex.add_re]
        exact add_nonpos (le_of_lt (hb j).1) ha
    cases a with
    | nil => exact (ha rfl).elim
    | cons j a =>
      change s.re < (s - (wt j + (a.map wt).sum)).re
      rw [Complex.sub_re, Complex.add_re]
      linarith [show (wt j).re < 0 from (hb j).1, hsum a]
  · intro v
    exact hnil (E v)
  · intro v a
    have hE := RationalAdjunction.coefficientMap_enveloping (Q.normalizedParabolic Z)
      Q.ambient_preservesBracket D e (UniversalEnvelopingAlgebra.ι ℂ (Q.grading : 𝔤)) v
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply] at hE
    change E ((X).action (Q.grading : 𝔤) v) = D (T : 𝔤) (E v) at hE
    change F (E ((X).action (Q.grading : 𝔤) v)) a = _
    rw [hE]
    exact hwt (E v) a

end ClassicalFPP.ProperThetaStableParabolic
