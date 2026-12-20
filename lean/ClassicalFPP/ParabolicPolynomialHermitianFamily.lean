import ClassicalFPP.ParabolicRhoTrace
import ClassicalFPP.PolynomialCharacterTwist
import ClassicalFPP.ParabolicDeterminantAdjoint

noncomputable section

open Polynomial UniversalEnvelopingAlgebra LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a u v

variable {A₀ B : Type a} {g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤

theorem leviRhoUCharacter_conjugation (x : Q.l) :
    Q.leviRhoUCharacter (Q.leviConjugation x) = -conj (Q.leviRhoUCharacter x) := by
  let τ (y : Q.l) := LinearMap.trace ℂ Q.u
    (Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic y))
  have he : τ (Q.leviConjugation x) = -conj (τ x) := Q.trace_radicalAction_levi_conjugation x
  change (1 / 2 : ℂ) * τ (Q.leviConjugation x) = -conj ((1 / 2 : ℂ) * τ x)
  have hc : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div],
      Complex.conj_ofReal]
  rw [he, map_mul, hc, mul_neg]

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)
  (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)

local notation "σ₀" => Q.leviDeterminantTwist σ
local notation "χ" => Q.leviRhoUCharacter
local notation "twist" => fun t : ℝ ↦ characterTwistAt V σ₀ χ (t : ℂ)
local notation "d" => fun t : ℝ ↦ LieHom.comp (twist t) Q.oppositeLeviProjection
local notation "I" => fun t : ℝ ↦ compactLieInducedModule Q.oppositeParabolic (d t)
local notation "j" => fun t : ℝ ↦ compactLieInducedGenerator Q.oppositeParabolic (d t)

private theorem normalizedRhoTwist_adjoint
    (h : ∀ (x : Q.l) v w, b (σ x v) w = b v (-σ (Q.leviConjugation x) w))
    (t : ℝ) (x : Q.l) (v w : V) :
    b (twist t x v) w = b v (-twist t (Q.leviConjugation x) w) := by
  have hχ : (t : ℂ) * χ (Q.leviConjugation x) = -conj ((t : ℂ) * χ x) := by
    rw [Q.leviRhoUCharacter_conjugation, map_mul, Complex.conj_ofReal, mul_neg]
  have hb := Q.leviDeterminantTwist_adjoint σ b h x v w
  change b (twist t x v) w = b v (-(twist t (Q.leviConjugation x) w))
  rw [characterTwistAt_apply, characterTwistAt_apply, hχ]
  simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
    neg_add, map_neg, neg_smul, neg_neg]
  have hb' : b (σ₀ x v) w = -b v (σ₀ (Q.leviConjugation x) w) := by
    simpa only [LinearMap.neg_apply, map_neg] using hb
  rw [hb'] <;> rfl

/-- The Lie algebra character deformation of the normalized opposite inducing action
is the determinant twist of the deformed Levi action. -/
theorem normalizedRhoTwist_action (t : ℝ) (x : Q.l) (v : V) :
    twist t x v = Q.leviDeterminantTwist (characterTwistAt V σ χ (t : ℂ)) x v := by
  rw [characterTwistAt_apply, Q.leviDeterminantTwist_apply,
    Q.leviDeterminantTwist_apply, characterTwistAt_apply]
  abel

/-- The normalized opposite enveloping modules along the nilradical half-sum
deformation carry invariant Hermitian forms with polynomial real matrix coefficients
on every pair of fixed enveloping expressions in the inducing generators. -/
theorem exists_polynomialOppositeHermitianFamily_with_restriction (hs : b.IsSymm)
    (h : ∀ (x : Q.l) v w, b (σ x v) w = b v (-σ (Q.leviConjugation x) w)) :
    ∃ H : ∀ t : ℝ, I t →ₗ⋆[ℂ] I t →ₗ[ℂ] ℂ,
      (∀ t : ℝ, (H t).IsSymm) ∧
      (∀ (t : ℝ) v w, H t (j t v) (j t w) = b v w) ∧
      (∀ (t : ℝ) (u : U) x y, H t (u • x) y = H t x (complexEnvelopingAdjoint g₀ u • y)) ∧
      ∀ (u₁ u₂ : U) (v w : V), ∃ p : ℝ[X], ∀ t : ℝ,
        p.eval t = (H t (u₁ • j t v) (u₂ • j t w)).re := by
  choose H hsym hc hinv using fun t : ℝ ↦
    Q.exists_oppositeEnvelopingHermitian (twist t) b hs (normalizedRhoTwist_adjoint Q σ b h t)
  refine ⟨H, hsym, ?_, hinv, fun u₁ u₂ v w ↦ ?_⟩
  · intro t v w
    simpa only [one_smul, envelopingProjection, ParabolicPBW.projection_one, map_one,
      Module.End.one_apply] using hc t v w 1
  ·
    let a := complexEnvelopingAdjoint g₀ u₁ * u₂
    obtain ⟨p, hp⟩ := envelopingCharacterTwist_polynomial σ₀ χ (Q.envelopingProjection a) (b v) w
    refine ⟨p, fun t ↦ ?_⟩
    have he := hinv t u₁ (j t v) (u₂ • j t w)
    rw [smul_smul] at he
    exact (hp t).trans (congrArg Complex.re ((hc t v w a).symm.trans he.symm))

/-- The invariant opposite induced forms have polynomial real coefficients. -/
theorem exists_polynomialOppositeHermitianFamily (hs : b.IsSymm)
    (h : ∀ (x : Q.l) v w, b (σ x v) w = b v (-σ (Q.leviConjugation x) w)) :
    ∃ H : ∀ t : ℝ, I t →ₗ⋆[ℂ] I t →ₗ[ℂ] ℂ,
      (∀ t : ℝ, (H t).IsSymm) ∧
      (∀ (t : ℝ) (u : U) x y, H t (u • x) y = H t x (complexEnvelopingAdjoint g₀ u • y)) ∧
      ∀ (u₁ u₂ : U) (v w : V), ∃ p : ℝ[X], ∀ t : ℝ,
        p.eval t = (H t (u₁ • j t v) (u₂ • j t w)).re := by
  obtain ⟨H, hsH, _, hinv, hpoly⟩ :=
    Q.exists_polynomialOppositeHermitianFamily_with_restriction σ b hs h
  exact ⟨H, hsH, hinv, hpoly⟩


end ClassicalFPP.ProperThetaStableParabolic
