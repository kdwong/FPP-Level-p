import ClassicalFPP.SplitSymplecticEndRankOneParabolicBasis
import ClassicalFPP.SplitSymplecticEndRankOneSmoothIwasawaFactorization

/-! The smooth original parabolic--compact factorization induces a
surjective sum of the two subgroup differentials at the identity. -/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem b_one : rankOneOriginalParabolicFactor (1 : Matrix.symplecticGroup (Fin 1) ℝ) = 1 := by
  apply Subtype.ext
  apply real_symplectic_fin_one_SL2_homeomorph.injective
  simp [rankOneOriginalParabolicFactor, sl2IwasawaParabolicFactor,
    sl2IwasawaUnipotentParameter, sl2IwasawaLogRadius, sl2IwasawaRadius]

private theorem k_one : rankOneOriginalCompactFactor (1 : Matrix.symplecticGroup (Fin 1) ℝ) = 1 := by
  apply Subtype.ext
  apply real_symplectic_fin_one_SL2_homeomorph.injective
  simp [rankOneOriginalCompactFactor, sl2IwasawaAngle, sl2IwasawaRadius]
  change rankOneSymplecticCircleHom (1 : Circle) = 1
  exact map_one rankOneSymplecticCircleHom

/-- The tangent images of the original real-line parabolic and compact
subgroups span the tangent space of the rank-one symplectic group. -/
theorem rankOneOriginal_parabolic_compact_tangentSum_surjective
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))] :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    Function.Surjective
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (realLineParabolic 1 0).subtype 1).coprod
       (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (symplecticOrthogonalSubgroup (Fin 1)).subtype 1)) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  letI : IsTopologicalGroup (Matrix.symplecticGroup (Fin 1) ℝ) :=
    real_symplectic_fin_one_SL2_homeomorph.toHomeomorph.isInducing.topologicalGroup
      real_symplectic_fin_one_SL2_homeomorph.toMonoidHom
  let B := realLineParabolic 1 0
  let K := symplecticOrthogonalSubgroup (Fin 1)
  let f : B × K → Matrix.symplecticGroup (Fin 1) ℝ :=
    fun p ↦ (p.1 : Matrix.symplecticGroup (Fin 1) ℝ) * p.2
  let q : Matrix.symplecticGroup (Fin 1) ℝ → B × K :=
    fun g ↦ (rankOneOriginalParabolicFactor g, rankOneOriginalCompactFactor g)
  have hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ B.subtype :=
    rankOneParabolic_inclusion_smooth
  have hK : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ K.subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  have hf : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin n → ℝ))
      𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f :=
    (hB.comp contMDiff_fst).mul (hK.comp contMDiff_snd)
  have hq : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin n → ℝ)) ∞ q :=
    (rankOneOriginalParabolicFactor_smooth).prodMk
      (rankOneOriginalCompactFactor_smooth n)
  have hq1 : q 1 = (1, 1) := by
    simp [q, b_one, k_one]
  have hcomp : f ∘ q = id := by
    funext g
    exact (rankOneOriginal_smooth_parabolic_compact g).symm
  intro X
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ)
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin n → ℝ)) q 1 X, ?_⟩
  have h := mfderiv_comp_apply (f := q) (g := f) 1
    (hf.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp)) X
  rw [hcomp, hq1, mfderiv_id] at h
  have hdf (v : (ℝ × ℝ) × (Fin n → ℝ)) :
      mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin n → ℝ))
        𝓘(ℝ, ℝ × ℝ × ℝ) f (1, 1) v =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) K.subtype 1) v := by
    change @Eq (ℝ × ℝ × ℝ)
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin n → ℝ))
        𝓘(ℝ, ℝ × ℝ × ℝ) f (1, 1) v)
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) K.subtype 1) v)
    rw [mfderiv_prod_eq_add_apply (hf.mdifferentiableAt (by simp))]
    have h₁ : (fun x : B ↦ f (x, 1)) = B.subtype := by
      funext x
      simp [f]
    have h₂ : (fun y : K ↦ f (1, y)) = K.subtype := by
      funext y
      simp [f]
    rw [h₁, h₂]
    rfl
  exact (hdf _).symm.trans h.symm
