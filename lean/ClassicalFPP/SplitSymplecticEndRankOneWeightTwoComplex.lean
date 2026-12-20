import ClassicalFPP.SplitSymplecticEndRankOneUnconditionalTransition

/-! The rank-one weight-two scalar at every regular complex parameter. -/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd ClassicalFPP.SectionThree
open Langlands.RealCoveringGroups Representation
open scoped Manifold ContDiff TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 12000000

/-- Every Lie-algebra intertwiner between the original rank-one principal
series at `x` and `-x` that fixes normalized spherical vectors acts on the
normalized weight-two vectors by `(1-x)/(1+x)`, provided `x ≠ -1`. -/
theorem rankOneOriginal_weightTwo_scalar_of_normalized_intertwiner
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (x : ℂ) (hx : x + 1 ≠ 0) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    let P := rankOneOriginalPrincipalSeries x
    let Q := rankOneOriginalPrincipalSeries (-x)
    ∀ T : P.toRepresentation.IntertwiningMap Q.toRepresentation,
      (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ)
          (Matrix.symplecticGroup (Fin 1) ℝ)) (f : P.toSubmodule),
        T (rankOneOriginalLieAction x X f) =
          rankOneOriginalLieAction (-x) X (T f)) →
      (∀ (f : P.toSubmodule) (g : Q.toSubmodule),
        (∀ u : symplecticOrthogonalSubgroup (Fin 1),
          f.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) = 1) →
        (∀ u : symplecticOrthogonalSubgroup (Fin 1),
          g.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) = 1) →
        T f = g) →
      ∃ (f₂ : P.toSubmodule) (g₂ : Q.toSubmodule),
        (∀ t : ℝ, f₂.val.val (rankOneSymplecticRotation t :
          Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) ∧
        (∀ t : ℝ, g₂.val.val (rankOneSymplecticRotation t :
          Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) ∧
        T f₂ = ((1 - x) / (1 + x)) • g₂ := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
    (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  dsimp only
  intro T hLie hnorm
  obtain ⟨f₀, f₂, hf₀, hf₂, hraisePos⟩ :=
    exists_rankOneOriginal_raising_transition n x
  obtain ⟨g₀, g₂, hg₀, hg₂, hraiseNeg⟩ :=
    exists_rankOneOriginal_raising_transition n (-x)
  refine ⟨f₂, g₂, hf₂, hg₂, ?_⟩
  have hT₀ : T f₀ = g₀ := hnorm f₀ g₀ hf₀ hg₀
  let X := rankOneRaisingRoot rankOneSymplecticRootLieHom
  have hleft : ((x + 1) / 2) • T f₂ =
      T (rankOneOriginalLieAction x X f₀) :=
    ((map_smul T ((x + 1) / 2) f₂).symm).trans
      (congrArg T hraisePos.symm)
  have hroot := hLie X f₀
  have hright : rankOneOriginalLieAction (-x) X (T f₀) =
      ((-x + 1) / 2) • g₂ := by
    rw [hT₀]
    exact hraiseNeg
  have hscaled : ((x + 1) / 2) • T f₂ = ((-x + 1) / 2) • g₂ :=
    hleft.trans (hroot.trans hright)
  have hdenom : (x + 1) / 2 ≠ 0 := div_ne_zero hx (by norm_num)
  have hinj : Function.Injective (fun v : (rankOneOriginalPrincipalSeries (-x)).toSubmodule ↦
      ((x + 1) / 2) • v) := smul_right_injective _ hdenom
  apply hinj
  have hcoef : ((x + 1) / 2) * ((1 - x) / (1 + x)) = (-x + 1) / 2 := by
    have hx' : 1 + x ≠ 0 := by simpa only [add_comm] using hx
    field_simp [hx, hx']
    ring
  change ((x + 1) / 2) • T f₂ = ((x + 1) / 2) • (((1 - x) / (1 + x)) • g₂)
  rw [smul_smul, hcoef]
  exact hscaled
