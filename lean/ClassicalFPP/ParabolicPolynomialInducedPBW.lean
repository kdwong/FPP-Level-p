import ClassicalFPP.PolynomialInducedPBWCoordinates
import ClassicalFPP.UniformOppositePBWDeformation

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups Polynomial
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The opposite induced modules under a Levi character deformation admit
uniform PBW coordinates with polynomial real and imaginary coefficients. -/
theorem exists_polynomialOppositePBWCoordinates
    (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Q.l →ₗ⁅ℂ⁆ ℂ) :
    ∃ (I : Type g) (o : LinearOrder I) (b : Module.Basis I ℂ Q.u)
      (E : ∀ t : ℝ,
        compactLieInducedModule Q.oppositeParabolic
          ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) ≃ₗ[ℂ]
            ((I →₀ ℕ) →₀ V)),
      letI : LinearOrder I := o
      (∀ (t : ℝ) (α : I →₀ ℕ) (v : V),
        E t ((complementPBWMonomial b α) •
          compactLieInducedGenerator Q.oppositeParabolic
            ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) v) =
              Finsupp.single α v) ∧
      (∀ (t : ℝ) (n : ℕ)
          (w : compactLieInducedModule Q.oppositeParabolic
            ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection)),
        w ∈ compactLieInducedFiltration Q.oppositeParabolic
          ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) n ↔
          ∀ α ∈ (E t w).support, Finsupp.degree α ≤ n) ∧
      (∀ (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀))
        (v : V) (α : I →₀ ℕ) (ℓ : V →ₗ[ℂ] ℂ),
        ∃ p q : ℝ[X], ∀ t : ℝ,
          p.eval t = (ℓ (E t (u • compactLieInducedGenerator Q.oppositeParabolic
            ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) v) α)).re ∧
          q.eval t = (ℓ (E t (u • compactLieInducedGenerator Q.oppositeParabolic
            ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) v) α)).im) ∧
      ∀ (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀))
        (v : V) (α β : I →₀ ℕ) (ℓ : V →ₗ[ℂ] ℂ),
        ∃ p q : ℝ[X], ∀ t : ℝ,
          p.eval t = (ℓ (E t (u • (E t).symm (Finsupp.single β v)) α)).re ∧
          q.eval t = (ℓ (E t (u • (E t).symm (Finsupp.single β v)) α)).im := by
  classical
  obtain ⟨I, o, b, E, hgen, hfil⟩ :=
    Q.exists_uniformOppositePBWCoordinates
      (fun t ↦ characterTwistAt V σ χ (t : ℂ))
  letI : LinearOrder I := o
  let J := Module.Free.ChooseBasisIndex ℂ Q.oppositeParabolic
  let c : Module.Basis J ℂ Q.oppositeParabolic :=
    Module.Free.chooseBasis ℂ Q.oppositeParabolic
  letI : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  have hE (t : ℝ) (α : I →₀ ℕ) (v : V) :
      E t (complementPBWMonomial b α •
        compactLieInducedGenerator Q.oppositeParabolic
          ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) v) =
            Finsupp.single α v := by
    simpa only [complementPBWMonomial] using hgen t α v
  have ht (t : ℝ) :
      ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) =
        characterTwistAt V (σ.comp Q.oppositeLeviProjection)
          (χ.comp Q.oppositeLeviProjection) (t : ℂ) :=
    (characterTwistAt_comp σ χ Q.oppositeLeviProjection (t : ℂ)).symm
  refine ⟨I, o, b, E, hE, hfil, ?_, ?_⟩
  · intro u v α ℓ
    obtain ⟨p, hp⟩ := inducedPBWCoordinate_characterTwist_polynomial
      Q.oppositeParabolic Q.isCompl_radical_oppositeParabolic b c
      (σ.comp Q.oppositeLeviProjection) (χ.comp Q.oppositeLeviProjection)
      (fun t ↦ (characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection)
      ht E hE u v α ℓ
    obtain ⟨q, hq⟩ := inducedPBWCoordinate_characterTwist_imag_polynomial
      Q.oppositeParabolic Q.isCompl_radical_oppositeParabolic b c
      (σ.comp Q.oppositeLeviProjection) (χ.comp Q.oppositeLeviProjection)
      (fun t ↦ (characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection)
      ht E hE u v α ℓ
    exact ⟨p, q, fun t ↦ ⟨hp t, hq t⟩⟩
  · intro u v α β ℓ
    exact inducedPBWAction_characterTwist_polynomial
      Q.oppositeParabolic Q.isCompl_radical_oppositeParabolic b c
      (σ.comp Q.oppositeLeviProjection) (χ.comp Q.oppositeLeviProjection)
      (fun t ↦ (characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection)
      ht E hE u v α β ℓ

end ClassicalFPP.ProperThetaStableParabolic
