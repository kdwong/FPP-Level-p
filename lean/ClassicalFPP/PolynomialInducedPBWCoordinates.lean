import ClassicalFPP.InducedPBWCoefficientFormula
import ClassicalFPP.PolynomialCharacterTwist

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open UniversalEnvelopingAlgebra
open Polynomial

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Character twisting commutes with restriction along a Lie homomorphism. -/
theorem characterTwistAt_comp {L M V : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    [AddCommGroup V] [Module ℂ V]
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : L →ₗ⁅ℂ⁆ ℂ)
    (φ : M →ₗ⁅ℂ⁆ L) (t : ℂ) :
    characterTwistAt V (σ.comp φ) (χ.comp φ) t =
      (characterTwistAt V σ χ t).comp φ := by
  apply LieHom.ext
  intro x
  apply LinearMap.ext
  intro v
  simp only [characterTwistAt_apply, LieHom.comp_apply]

variable {g V I J : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [LinearOrder I] [LinearOrder J]
  (H : LieSubalgebra ℂ g) {P : Submodule ℂ g}
  (hP : IsCompl P H.toSubmodule)
  (b : Module.Basis I ℂ P) (c : Module.Basis J ℂ H)
  (σ : H →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : H →ₗ⁅ℂ⁆ ℂ)
  (d : ℝ → H →ₗ⁅ℂ⁆ Module.End ℂ V)
  (htwist : ∀ t : ℝ, d t = characterTwistAt V σ χ (t : ℂ))
  (E : ∀ t : ℝ,
    compactLieInducedModule H (d t) ≃ₗ[ℂ] ((I →₀ ℕ) →₀ V))
  (hE : ∀ (t : ℝ) (β : I →₀ ℕ) (v : V),
    E t (complementPBWMonomial b β •
      compactLieInducedGenerator H (d t) v) =
        Finsupp.single β v)

include hP c hE htwist in
/-- Each fixed PBW coordinate of the character-deformed induced action has
polynomial real matrix coefficients. -/
theorem inducedPBWCoordinate_characterTwist_polynomial
    (u : UniversalEnvelopingAlgebra ℂ g) (v : V)
    (α : I →₀ ℕ) (ℓ : V →ₗ[ℂ] ℂ) :
    ∃ p : ℝ[X], ∀ t : ℝ,
      p.eval t = (ℓ (E t (u • compactLieInducedGenerator H
        (d t) v) α)).re := by
  obtain ⟨p, hp⟩ := envelopingCharacterTwist_polynomial σ χ
    (relativePBWCoordinates H hP b c u α) ℓ v
  refine ⟨p, fun t ↦ ?_⟩
  rw [hp t, inducedPBWCoordinate_apply H hP b c (d t) (E t) (hE t), htwist t]

include hP c hE htwist in
/-- The imaginary coefficients of the same induced action are polynomial. -/
theorem inducedPBWCoordinate_characterTwist_imag_polynomial
    (u : UniversalEnvelopingAlgebra ℂ g) (v : V)
    (α : I →₀ ℕ) (ℓ : V →ₗ[ℂ] ℂ) :
    ∃ p : ℝ[X], ∀ t : ℝ,
      p.eval t = (ℓ (E t (u • compactLieInducedGenerator H (d t) v) α)).im := by
  obtain ⟨p, hp⟩ := inducedPBWCoordinate_characterTwist_polynomial
    H hP b c σ χ d htwist E hE u v α ((-Complex.I) • ℓ)
  refine ⟨p, fun t ↦ ?_⟩
  rw [hp t]
  change ((-Complex.I) * ℓ (E t (u • compactLieInducedGenerator H (d t) v) α)).re = _
  simp [Complex.mul_re]

include hP c hE htwist in
/-- Every matrix coefficient of the enveloping action between two fixed
PBW coordinates has polynomial real and imaginary parts. -/
theorem inducedPBWAction_characterTwist_polynomial
    (u : UniversalEnvelopingAlgebra ℂ g) (v : V)
    (α β : I →₀ ℕ) (ℓ : V →ₗ[ℂ] ℂ) :
    ∃ p q : ℝ[X], ∀ t : ℝ,
      p.eval t = (ℓ (E t (u • (E t).symm (Finsupp.single β v)) α)).re ∧
      q.eval t = (ℓ (E t (u • (E t).symm (Finsupp.single β v)) α)).im := by
  let w := u * complementPBWMonomial b β
  obtain ⟨p, hp⟩ := inducedPBWCoordinate_characterTwist_polynomial
    H hP b c σ χ d htwist E hE w v α ℓ
  obtain ⟨q, hq⟩ := inducedPBWCoordinate_characterTwist_imag_polynomial
    H hP b c σ χ d htwist E hE w v α ℓ
  refine ⟨p, q, fun t ↦ ?_⟩
  have he : (E t).symm (Finsupp.single β v) =
      complementPBWMonomial b β • compactLieInducedGenerator H (d t) v := by
    apply (E t).injective
    simpa only [LinearEquiv.apply_symm_apply] using (hE t β v).symm
  rw [he, smul_smul]
  exact ⟨hp t, hq t⟩

end ClassicalFPP
