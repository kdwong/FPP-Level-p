import ClassicalFPP.ParabolicPolynomialHermitianFamily
import ClassicalFPP.DeterminantTwistInfinitesimalCharacter
import ClassicalFPP.OppositePrimitiveCentralExclusion

noncomputable section

open Polynomial UniversalEnvelopingAlgebra LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "adj" => complexEnvelopingAdjoint g₀

section EnvelopingForm

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "d" => σ.comp Q.oppositeLeviProjection
local notation "I" => compactLieInducedModule Q.oppositeParabolic d
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic d

/-- An invariant Hermitian form with nondegenerate inducing restriction is
nondegenerate if every nonzero enveloping submodule meets the inducing space. -/
theorem oppositeEnvelopingForm_nondegenerate_of_intersection
    (meet : ∀ W : Submodule U I, W ≠ ⊥ → ∃ v : V, v ≠ 0 ∧ j v ∈ W)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.Nondegenerate)
    (H : I →ₗ⋆[ℂ] I →ₗ[ℂ] ℂ) (hs : H.IsSymm)
    (hbase : ∀ v w, H (j v) (j w) = b v w)
    (hinv : ∀ (u : U) x y, H (u • x) y = H x (adj u • y)) :
    H.Nondegenerate := by
  let R : Submodule U I :=
    { carrier := {x | ∀ y, H x y = 0}
      zero_mem' := by simp
      add_mem' := fun {x z} hx hz y ↦ by simp only [map_add, LinearMap.add_apply, hx y, hz y, add_zero]
      smul_mem' := fun u _ hx y ↦ (hinv u _ y).trans (hx (adj u • y)) }
  have hr : R = ⊥ := by
    by_contra h
    obtain ⟨v, hv, hmem⟩ := meet R h
    exact hv (hb.1 v fun w ↦ (hbase v w).symm.trans (hmem (j w)))
  have hl : H.SeparatingLeft := by
    intro x hx
    have hm : x ∈ R := hx
    rw [hr] at hm
    simpa using hm
  exact ⟨hl, fun x hx ↦ hl x fun y ↦ hs.eq_iff.mpr (hx y)⟩

end EnvelopingForm

variable (Z : Representations.{v} Q.leviPair)

local notation "σₜ" => fun t : ℝ ↦
  characterTwistAt Z.V (Q.leviDeterminantTwist Z.action) Q.leviRhoUCharacter (t : ℂ)
local notation "dₜ" => fun t : ℝ ↦ LieHom.comp (σₜ t) Q.oppositeLeviProjection
local notation "Iₜ" => fun t : ℝ ↦ compactLieInducedModule Q.oppositeParabolic (dₜ t)
local notation "jₜ" => fun t : ℝ ↦ compactLieInducedGenerator Q.oppositeParabolic (dₜ t)

/-- Every nonzero enveloping submodule of the actual half-trace deformation
meets the inducing image throughout the weakly good ray. -/
theorem exists_inducingVector_in_oppositeRhoDeformation_submodule
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam) (t : ℝ) (ht : 0 ≤ t)
    (W : Submodule U (Iₜ t)) (hW : W ≠ ⊥) :
    ∃ v : Z.V, v ≠ 0 ∧ jₜ t v ∈ W := by
  obtain ⟨p, hp, hscalar⟩ := Q.exists_leviRhoTwist_cartanCharacter Z lam hχ ((t : ℂ) + 2)
  have hparam : HasInfinitesimalCharacter (σₜ t) ((cartanEnvelopingEvaluation
      (lam + ((t : ℂ) + 2) • Q.rhoU + Q.rhoL)).comp p) := by
    change HasInfinitesimalCharacter
      (characterTwistAt Z.V (Q.leviDeterminantTwist Z.action) Q.leviRhoUCharacter (t : ℂ)) _
    rw [Q.normalizedRhoTwist_eq_characterTwist]
    exact hscalar
  exact Q.exists_inducingVector_in_oppositeInduced_submodule (σₜ t) lam hgood t ht p hp hparam W hW

set_option maxHeartbeats 550000 in
/-- The polynomial invariant Hermitian family is nondegenerate throughout
the weakly good half-trace deformation if the inducing form is nondegenerate. -/
theorem exists_nondegeneratePolynomialOppositeHermitianFamily
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (hs : b.IsSymm) (hb : b.Nondegenerate)
    (h : ∀ (x : Q.l) v w, b (Z.action x v) w = b v (-Z.action (Q.leviConjugation x) w)) :
    ∃ H : ∀ t : ℝ, Iₜ t →ₗ⋆[ℂ] Iₜ t →ₗ[ℂ] ℂ,
      (∀ t : ℝ, (H t).IsSymm) ∧
      (∀ (t : ℝ) v w, H t (jₜ t v) (jₜ t w) = b v w) ∧
      (∀ t ≥ 0, (H t).Nondegenerate) ∧
      (∀ (t : ℝ) (u : U) x y, H t (u • x) y = H t x (adj u • y)) ∧
      ∀ (u₁ u₂ : U) (v w : Z.V), ∃ p : ℝ[X], ∀ t : ℝ,
        p.eval t = (H t (u₁ • jₜ t v) (u₂ • jₜ t w)).re := by
  obtain ⟨H, hsym, hbase, hinv, hpoly⟩ :=
    Q.exists_polynomialOppositeHermitianFamily_with_restriction Z.action b hs h
  refine ⟨H, hsym, hbase, fun t ht ↦ ?_, hinv, hpoly⟩
  exact Q.oppositeEnvelopingForm_nondegenerate_of_intersection (σₜ t)
    (Q.exists_inducingVector_in_oppositeRhoDeformation_submodule Z lam hgood hχ t ht)
    b hb (H t) (hsym t) (hbase t) (hinv t)

end ClassicalFPP.ProperThetaStableParabolic
