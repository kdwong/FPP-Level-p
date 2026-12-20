import ClassicalFPP.SplitSymplecticEndRankOneSmoothIwasawaFactorization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries

/-!
# Compact realization of the original rank-one normalized principal series

The smooth parabolic--compact factorization identifies the original
symplectic principal series with smooth compact induction from the
restriction of its actual normalized inducing character.
-/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd ClassicalFPP.NormalizedParabolic
open Langlands.RealCoveringGroups Representation
open scoped Manifold ContDiff
set_option autoImplicit false

theorem exists_rankOneOriginal_compact_realization
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (x : ℂ) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    let B := realLineParabolic 1 0
    let K := symplecticOrthogonalSubgroup (Fin 1)
    let C := B.comap K.subtype
    let P := rankOneOriginalPrincipalSeries x
    let Q := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, Fin n → ℝ)
      (MonoidHom.id K) C.subtype
      ((rankOneOriginalInducingRepresentation x).comp
        (K.subtype.subgroupComap B))
    ∃ e : Representation.Equiv P.toRepresentation Q.toRepresentation,
      ∀ (f : P.toSubmodule) (u : K),
        (e f).val.val u = f.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  dsimp only
  let B := realLineParabolic 1 0
  let K := symplecticOrthogonalSubgroup (Fin 1)
  let σ := rankOneOriginalInducingRepresentation x
  have hK : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (K.subtype : K → Matrix.symplecticGroup (Fin 1) ℝ) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype
      continuous_subtype_val
  have hm : Continuous (1 : B →* PUnit.{1}) := continuous_const
  have hσ (v : ℂ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞
      (fun p : B ↦ σ p v) := by
    change ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞
      (fun p : B ↦ normalizedInducingRepresentation
        (1 : B →* PUnit.{1}) (logRealLineCharacter 1 0)
        (Representation.trivial ℂ PUnit.{1} ℂ)
        (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
        ((x • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ) p v)
    exact contMDiff_normalizedInducingRepresentation
      𝓘(ℝ, ℝ × ℝ) (1 : B →* PUnit.{1})
      (logRealLineCharacter 1 0)
      (Representation.trivial ℂ PUnit.{1} ℂ)
      (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
      ((x • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ)
      hm rankOneParabolic_log_smooth v
  exact exists_equiv_smoothFiniteCoinduced_restriction
    𝓘(ℝ, ℝ × ℝ × ℝ) B K 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℝ)
    σ hK rankOneOriginalParabolicFactor rankOneOriginalCompactFactor
    (fun g ↦ (rankOneOriginal_smooth_parabolic_compact g).symm)
    rankOneOriginalParabolicFactor_smooth
    (rankOneOriginalCompactFactor_smooth n)
    (contMDiff_finiteRepresentation_action σ hσ)
