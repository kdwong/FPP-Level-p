import ClassicalFPP.ParabolicCompactHermitian
import ClassicalFPP.OppositeRhoHermitianNondegenerate
import ClassicalFPP.RationalHermitianForm

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal) (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "γ" => Q.ambientPairConjugation hP
local notation "σ" => Q.leviDeterminantTwist Z.action
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (Q.normalizedOppositeAction Z)

variable (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
  (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
  (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP)) (hb : b.toForm.Nondegenerate)

include lam hgood hχ hb

set_option maxHeartbeats 650000 in
/-- The normalized form at the weakly good parameter is nondegenerate and
invariant for the algebraic pair. -/
theorem exists_nondegenerate_normalizedOppositeAlgebraicHermitian :
    ∃ H : (I).InvariantHermitianForm γ, H.toForm.Nondegenerate ∧
      ∀ v w, H.toForm (j v) (j w) = b.toForm v w := by
  obtain ⟨H, hbase, hinv⟩ := Q.exists_normalizedOppositeAlgebraicHermitian Z hP b
  obtain ⟨p, hp, hscalar⟩ := Q.exists_leviRhoTwist_cartanCharacter Z lam hχ 2
  have hzero : characterTwistAt Z.V σ Q.leviRhoUCharacter 0 = σ := by
    apply LieHom.ext
    intro x
    apply LinearMap.ext
    intro v
    rw [characterTwistAt_apply, zero_mul, zero_smul, add_zero]
  have hnorm : characterTwistAt Z.V Z.action Q.leviRhoUCharacter 2 = σ := by
    have h := Q.normalizedRhoTwist_eq_characterTwist Z.action 0
    rw [hzero, zero_add] at h
    exact h.symm
  rw [hnorm] at hscalar
  refine ⟨H, ?_, hbase⟩
  apply Q.oppositeEnvelopingForm_nondegenerate_of_intersection σ _ b.toForm hb
    H.toForm H.hermitian hbase hinv
  refine Q.exists_inducingVector_in_oppositeInduced_submodule σ lam hgood 0 le_rfl p hp ?_
  simp only [Complex.ofReal_zero, zero_add]
  exact hscalar

variable (hB : AlgebraicPointsSeparate B)

local notation "D" => Representations.restrictedHermitianDual (I) γ hB Q.ambient_preservesBracket
local notation "ev" => Representations.restrictedHermitianEvaluation (I) γ hB Q.ambient_preservesBracket

set_option maxHeartbeats 750000 in
/-- The weakly good normalized form embeds the induced module in its rational
Hermitian dual and recovers the inducing form by evaluation. -/
theorem exists_injective_normalizedOppositeHermitianMap :
    ∃ F : (I) ⟶ D, Function.Injective (Representations.linearMap F) ∧
      ∀ v w, ev (Representations.linearMap F (j w)) (j v) = b.toForm v w := by
  obtain ⟨H, hH, hbase⟩ :=
    Q.exists_nondegenerate_normalizedOppositeAlgebraicHermitian hP Z lam hgood hχ b hb
  refine ⟨Representations.formToRestrictedHermitianDual (I) γ hB Q.ambient_preservesBracket H.toForm
      H.lieInvariant H.compactInvariant, ?_, ?_⟩
  · exact Representations.formToRestrictedHermitianDual_injective (I) γ hB Q.ambient_preservesBracket
      H.toForm H.lieInvariant H.compactInvariant hH
  · intro v w
    exact (Representations.formToRestrictedHermitianDual_evaluation (I) γ hB Q.ambient_preservesBracket
      H.toForm H.lieInvariant H.compactInvariant (j v) (j w)).trans (hbase v w)

end ClassicalFPP.ProperThetaStableParabolic
