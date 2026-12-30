import AlgebraicFPP.LeftOrdinaryComparison
import ClassicalFPP.PairSubquotients

/-! Ordinary comparison for arbitrary inducing modules with infinitesimal character. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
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
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "d" => Z.action.comp Q.oppositeLeviProjection
local notation "M" => compactLieInducedModule Q.oppositeParabolic d
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic d


set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

set_option backward.isDefEq.respectTransparency false in
/-- Every nonzero kernel meets the inducing space. The comparison is
injective on that space by the counit identity. -/
theorem rationalComparison_injective_of_character
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (t : ℝ) (ht : 0 ≤ t)
    (hχ : Q.HasLeviInfinitesimalCharacter Z (lam + ((t : ℂ) + 2) • Q.rhoU))
    (Y : Representations.{u} Q.ambientPair) (e : Y.V →ₗ[ℂ] Z.V)
    (f : Q.oppositeInducedPair Z ⟶ Y) (hf : e.comp (linearMap f) = Q.comparisonCounit Z) :
    Function.Injective (linearMap f) := by
  let I := Q.oppositeInducedPair Z
  let := I.coaction
  let K := stableKernel (morphism_intertwines f)
  let S := K.carrier
  have hS : ∀ x m, m ∈ S → I.action x m ∈ S := K.stable
  let W : Submodule U M :=
    { carrier := (S : Set I.V)
      zero_mem' := S.carrier.zero_mem
      add_mem' := S.carrier.add_mem
      smul_mem' := by
        intro u m hm
        induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing m with
        | «ι» x => exact hS x m hm
        | algebraMap c =>
          rw [IsScalarTower.algebraMap_smul]
          exact S.carrier.smul_mem c hm
        | add x y hx hy =>
          rw [add_smul]
          exact S.carrier.add_mem (hx hm) (hy hm)
        | mul x y hx hy =>
          rw [mul_smul]
          exact hx (hy hm) }
  apply (injective_iff_map_eq_zero _).mpr
  intro m hm
  by_contra hn
  have hW : W ≠ ⊥ := (Submodule.ne_bot_iff W).mpr ⟨m, hm, hn⟩
  obtain ⟨p, hp, hσ⟩ := hχ
  obtain ⟨v, hv, h⟩ := Q.exists_inducingVector_in_oppositeInduced_submodule
    Z.action lam hgood t ht p hp hσ W hW
  change linearMap f (j v) = 0 at h
  have he : e (linearMap f (j v)) = v :=
    (LinearMap.congr_fun hf _).trans (Q.comparisonCounit_generator Z v)
  rw [h, map_zero] at he
  exact hv he.symm

/-- Normalization shifts the infinitesimal character by twice the half-sum of the radical roots. -/
theorem normalizedLevi_character_shift
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    Q.HasLeviInfinitesimalCharacter (Q.normalizedLevi Z) (lam + (2 : ℂ) • Q.rhoU) := by
  obtain ⟨p, hp, hscalar⟩ := Q.determinantPowerLevi_hasLeviInfinitesimalCharacter Z lam 1 hχ
  have ha : (Q.determinantPowerLevi Z 1).action = (Q.normalizedLevi Z).action := by
    apply LieHom.ext
    intro x
    apply LinearMap.ext
    intro (z : Z.V)
    change characterTwistAt Z.V Z.action Q.leviRhoUCharacter (2 * (↑(1 : ℕ) : ℂ)) x z =
      Q.leviDeterminantTwist Z.action x z
    rw [characterTwistAt_apply, Q.leviDeterminantTwist_apply]
    have htrace : (2 * (↑(1 : ℕ) : ℂ)) * Q.leviRhoUCharacter x = Q.determinantTrace x := by
      change (2 * (↑(1 : ℕ) : ℂ)) * ((1 / 2 : ℂ) * Q.determinantTrace x) =
        Q.determinantTrace x
      simp only [Nat.cast_one, mul_one]
      ring
    rw [htrace]
    rfl
  rw [ha] at hscalar
  simp only [Nat.cast_one, mul_one] at hscalar
  exact ⟨p, hp, hscalar⟩


local notation "F" => Q.normalizedOppositeToCoinduced Z

/-- Injectivity of the normalized comparison requires neither simplicity
nor a choice of invariant Hermitian form. -/
theorem normalizedOppositeToCoinduced_injective_of_character
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    Function.Injective (linearMap (F)) := by
  have hL := Q.normalizedLevi_character_shift Z lam hχ
  exact Q.rationalComparison_injective_of_character (Q.normalizedLevi Z) lam hgood 0 le_rfl
    (by simpa only [Complex.ofReal_zero, zero_add] using hL)
    (Q.normalizedCoinduced.{u, u, u} Z) (Q.normalizedCoinductionCounit Z) (F)
    (Q.normalizedOppositeToCoinduced_counit Z)

/-- Ordinary normalized induction from the opposite parabolic agrees with
normalized coinduction for every module with weakly good infinitesimal character. -/
theorem normalizedOppositeToCoinduced_isIso_of_character
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam) : IsIso (F) := by
  let a := isoOfBijective (F)
    ⟨Q.normalizedOppositeToCoinduced_injective_of_character Z lam hgood hχ,
      Q.normalizedOppositeToCoinduced_surjective_of_weaklyGood Z hC lam hgood hχ⟩
  change IsIso a.hom
  infer_instance

end ClassicalFPP.ProperThetaStableParabolic
