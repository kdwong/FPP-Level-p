import AlgebraicFPP.LeftEvaluationCriterion
import ClassicalFPP.CoinducedLowestGrading
import ClassicalFPP.NormalizedCoinductionFiniteEvaluation
import ClassicalFPP.CompactLeviTangentDimension
import ClassicalFPP.NormalizedOppositeIrreducibility

/-! The ordinary normalized parabolic comparison in the weakly good range. -/

noncomputable section

set_option quotPrecheck false

open CategoryTheory TauCeti.Comodule WithConv Langlands.RealCoveringGroups LieAlgebra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

section GradedSection

universe a g w

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {V : Type w} [AddCommGroup V] [Module ℂ V] (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

variable {M : Type w} [AddCommGroup M] [Module ℂ M]
  (ρ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ M) (ε : M →ₗ[ℂ] V)

private theorem surjective_of_graded_section {N : Type w} [AddCommGroup N] [Module ℂ N]
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (p : Z (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z : Z (U Q.l), (z : U Q.l) - Umap j (p z) ∈ Submodule.span ℂ
      {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι (x : Q.l) * v})
    (hχ : HasInfinitesimalCharacter σ ((cartanEnvelopingEvaluation
      ((lam + (2 : ℂ) • Q.rhoU) + Q.rhoL)).comp p))
    (hX : HasInfinitesimalCharacter ρ (Q.C.centralCharacter (lam + Q.rhoU)))
    (hε : ∀ (x : Q.l) (v : M), ε (ρ (x : 𝔤) v) = σ x (ε v))
    (s : ℂ) (hs : ∀ v, σ Q.gradingInLevi v = s • v)
    (A : Module.End ℂ M) (hA : ρ (Q.grading : 𝔤) = A)
    (f : N →ₗ[ℂ] M) (g : V →ₗ[ℂ] N) (τ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ N)
    (hf : ∀ x w, f (τ x w) = ρ x (f w))
    (hgrade : (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧
      (∀ z : ℂ, z.re < s.re → A.eigenspace z = ⊥) ∧
      ∀ z : ℂ, z.re ≤ s.re → ∀ v ∈ A.eigenspace z, f (g (ε v)) = v)
    (hsep : ∀ v : M, ε v = 0 → (∀ x : Q.oppositeRadical, ρ (x : 𝔤) v = 0) → v = 0) :
    Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  refine Q.eq_top_of_weaklyGood_evaluation σ ρ ε lam hgood p hp hχ hX hε s hs f.range ?_ ?_ ?_ hsep
  · rintro x _ ⟨w, rfl⟩
    exact ⟨_, hf x w⟩
  · rw [hA]
    exact hgrade.1
  · intro z v hv hz
    rw [hA] at hv
    have h := hgrade.2.2 z hz v (Module.End.mem_eigenspace_iff.mpr hv)
    refine ⟨⟨_, h⟩, fun he ↦ ?_⟩
    rw [he, map_zero, map_zero] at h
    exact h.symm

end GradedSection

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => Q.normalizedLevi Z

private abbrev comparisonTarget : Representations.{u} Q.ambientPair :=
  Q.normalizedCoinduced.{u, u, u} Z
private abbrev gradedCoinductionCounit : (comparisonTarget Q Z).V →ₗ[ℂ] Z.V :=
  Q.normalizedCoinductionCounit Z

local notation "X" => comparisonTarget Q Z
local notation "ε" => gradedCoinductionCounit Q Z
local notation "F" => Q.normalizedOppositeToCoinduced Z
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic ((L).action.comp Q.oppositeLeviProjection)

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

private theorem determinant_shift_for_comparison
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

private theorem normalized_counit_levi (x : Q.l) (v : (X).V) :
    ε ((X).action (x : 𝔤) v) = (L).action x (ε v) := by
  let y := LieSubalgebra.inclusion Q.levi_le_parabolic x
  refine ((Q.normalizedCoinductionCounit_intertwines Z).1 y v).trans ?_
  change (L).action (Q.projection y) (ε v) = _
  rw [show Q.projection y = x from Q.projection_levis x]

private theorem normalized_counit_separates_primitive (v : (X).V)
    (he : ε v = 0) (h : ∀ x : Q.oppositeRadical, (X).action (x : 𝔤) v = 0) : v = 0 := by
  let I := TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.oppositeRadical.incl
  let D := UniversalEnvelopingAlgebra.lift ℂ (X).action
  have scalar (a : UniversalEnvelopingAlgebra ℂ Q.oppositeRadical) : ∃ c : ℂ, D (I a) v = c • v := by
    induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | «ι» x =>
      refine ⟨0, ?_⟩
      dsimp only [D, I]
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply, zero_smul]
      exact h x
    | algebraMap c =>
      exact ⟨c, by rw [I.commutes, D.commutes, Module.algebraMap_end_apply]⟩
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, map_add, LinearMap.add_apply, hc, hd, add_smul]⟩
    | mul a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨d * c, by rw [map_mul, map_mul, Module.End.mul_apply, hd, map_smul, hc, mul_smul]⟩
  apply Q.normalizedCoinduction_oppositeEvaluation_separates Z
  intro a
  obtain ⟨c, hc⟩ := scalar a
  change ε (D (I a) v) = 0
  rw [hc, map_smul, he, smul_zero]

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the weakly good range the normalized coinduced module is generated
by the image of the inducing vectors. This conclusion uses the infinitesimal
character and does not require an invariant Hermitian form. -/
theorem normalizedOppositeToCoinduced_surjective_of_weaklyGood
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (lam : Module.Dual ℂ Q.C.h)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam)) (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    Function.Surjective (linearMap (F)) := by
  obtain ⟨p, hp, hL⟩ := Q.determinant_shift_for_comparison Z lam hχ
  obtain ⟨s, hs⟩ := Q.exists_gradingInLevi_scalar_of_infinitesimalCharacter (L).action _ hL
  obtain ⟨t, ht⟩ := Q.exists_compactLeviTangent_grading hC
  let _ : TauCeti.Comodule ℂ B (X).V := (X).coaction
  let A : Module.End ℂ (X).V := coactComponent (tangentFunctional B t)
  have hA : (X).action (Q.grading : 𝔤) = A :=
    (congrArg (fun x : 𝔤 ↦ (X).action x) ht).symm.trans ((X).differential t)
  exact Q.surjective_of_graded_section (L).action (X).action (ε)
    lam hgood p hp hL (Q.normalizedCoinduced_hasInfinitesimalCharacter Z lam hχ)
    (Q.normalized_counit_levi Z) s hs A hA
    (linearMap (F)) (j) (Q.oppositeInducedPair (L)).action (morphism_intertwines (F)).1
    (Q.normalizedCoinduced_lowest_grading Z t ht s hs)
    (Q.normalized_counit_separates_primitive Z)

/-- The normalized comparison is an isomorphism for every irreducible
inducing module with weakly good infinitesimal character. -/
theorem normalizedOppositeToCoinduced_isIso_of_weaklyGood
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam) : IsIso (F) := by
  let a := isoOfBijective (F)
    ⟨Q.normalizedOppositeToCoinduced_injective Z hZ lam hgood hχ,
      Q.normalizedOppositeToCoinduced_surjective_of_weaklyGood Z hC lam hgood hχ⟩
  change IsIso a.hom
  infer_instance

end ClassicalFPP.ProperThetaStableParabolic
