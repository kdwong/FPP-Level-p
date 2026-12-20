import ClassicalFPP.SplitSymplecticEndRankOneSmoothIwasawaRadius
import ClassicalFPP.SectionThreeSl2Factorization
import ClassicalFPP.SplitSymplecticEndRankOneRotationCompact
import ClassicalFPP.SplitSymplecticEndRankOneParabolicAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2DiagonalDifferential

/-!
# Smooth upper-triangular and compact factors in real rank one

The inverse Iwasawa coordinates give globally smooth factors in the
upper-triangular--compact decomposition of the original special linear group.
-/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.SectionThree
open ClassicalFPP.SplitSymplecticEnd
open scoped Manifold ContDiff
set_option autoImplicit false

def sl2IwasawaCompactFactor (g : RealCoveringGroup.RealSL 2) :
    RealCoveringGroup.RealSL 2 :=
  (sl2CircleRotation (sl2IwasawaAngle g⁻¹))⁻¹

def sl2IwasawaParabolicFactor (g : RealCoveringGroup.RealSL 2) :
    RealCoveringGroup.RealSL 2 :=
  (sl2Unipotent (sl2IwasawaUnipotentParameter g⁻¹))⁻¹ *
    (sl2Diagonal (sl2IwasawaLogRadius g⁻¹))⁻¹

theorem sl2IwasawaCompactFactor_smooth :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      sl2IwasawaCompactFactor := by
  have hi : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Inv.inv : RealCoveringGroup.RealSL 2 → RealCoveringGroup.RealSL 2) :=
    contMDiff_inv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (n := ∞)
  exact hi.comp (sl2CircleRotation_smooth.comp
    (sl2IwasawaAngle_smooth.comp hi))

theorem sl2IwasawaParabolicFactor_smooth :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      sl2IwasawaParabolicFactor := by
  have hi : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Inv.inv : RealCoveringGroup.RealSL 2 → RealCoveringGroup.RealSL 2) :=
    contMDiff_inv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (n := ∞)
  have hn := hi.comp (contMDiff_sl2Unipotent.comp
    (sl2IwasawaUnipotentParameter_smooth.comp hi))
  have ha := hi.comp (contMDiff_sl2Diagonal.comp
    (sl2IwasawaLogRadius_smooth.comp hi))
  exact hn.mul ha

theorem sl2IwasawaParabolicFactor_mem (g : RealCoveringGroup.RealSL 2) :
    sl2IwasawaParabolicFactor g ∈ sl2UpperTriangular :=
  sl2UpperTriangular.mul_mem
    (sl2UpperTriangular.inv_mem
      (sl2Unipotent_mem_upperTriangular _))
    (sl2UpperTriangular.inv_mem
      (sl2Diagonal_mem_upperTriangular _))

theorem sl2Iwasawa_parabolic_compact (g : RealCoveringGroup.RealSL 2) :
    g = sl2IwasawaParabolicFactor g * sl2IwasawaCompactFactor g := by
  have h := congrArg Inv.inv (sl2_iwasawa_decomposition g⁻¹)
  simpa only [sl2IwasawaParabolicFactor, sl2IwasawaCompactFactor,
    inv_inv, mul_inv_rev, mul_assoc] using h

theorem sl2CircleRotation_mul (z w : Circle) :
    sl2CircleRotation (z * w) =
      sl2CircleRotation z * sl2CircleRotation w := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  rw [← Circle.exp_add, sl2CircleRotation_exp,
    sl2CircleRotation_exp, sl2CircleRotation_exp, sl2Rotation_add]

def rankOneSymplecticCircleHom :
    Circle →* symplecticOrthogonalSubgroup (Fin 1) where
  toFun z := ⟨real_symplectic_fin_one_SL2_homeomorph.symm
      (sl2CircleRotation z), by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective z
        simpa only [sl2CircleRotation_exp] using
          rank_one_rotation_preimage_mem_compact t⟩
  map_one' := by
    apply Subtype.ext
    change real_symplectic_fin_one_SL2_homeomorph.symm
      (sl2CircleRotation 1) = 1
    simp only [sl2CircleRotation_one, map_one]
  map_mul' z w := by
    apply Subtype.ext
    change real_symplectic_fin_one_SL2_homeomorph.symm
      (sl2CircleRotation (z * w)) =
        real_symplectic_fin_one_SL2_homeomorph.symm (sl2CircleRotation z) *
          real_symplectic_fin_one_SL2_homeomorph.symm (sl2CircleRotation w)
    rw [sl2CircleRotation_mul, map_mul]

theorem rankOneSymplecticCircleHom_continuous :
    Continuous rankOneSymplecticCircleHom := by
  apply continuous_induced_rng.mpr
  exact real_symplectic_fin_one_SL2_homeomorph.symm.continuous.comp
    continuous_sl2CircleRotation

theorem rankOneSymplecticCircleHom_smooth
    {n : ℕ}
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))] :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin n → ℝ) ∞
      rankOneSymplecticCircleHom :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom
    rankOneSymplecticCircleHom rankOneSymplecticCircleHom_continuous

def rankOneOriginalCompactFactor (g : Matrix.symplecticGroup (Fin 1) ℝ) :
    symplecticOrthogonalSubgroup (Fin 1) :=
  (rankOneSymplecticCircleHom
    (sl2IwasawaAngle
      ((real_symplectic_fin_one_SL2_homeomorph g)⁻¹)))⁻¹

theorem rankOneOriginalCompactFactor_smooth
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))] :
    letI := rankOneSymplecticChartedSpace
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
      rankOneOriginalCompactFactor := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  have hE := rankOneSymplecticSL2_isLocalDiffeomorph.contMDiff
  have hiSL : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Inv.inv : RealCoveringGroup.RealSL 2 → RealCoveringGroup.RealSL 2) :=
    contMDiff_inv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (n := ∞)
  have hiK : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
      (Inv.inv : symplecticOrthogonalSubgroup (Fin 1) →
        symplecticOrthogonalSubgroup (Fin 1)) :=
    contMDiff_inv (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞)
  exact hiK.comp (rankOneSymplecticCircleHom_smooth.comp
    (sl2IwasawaAngle_smooth.comp (hiSL.comp hE)))

def rankOneOriginalParabolicFactor (g : Matrix.symplecticGroup (Fin 1) ℝ) :
    realLineParabolic 1 0 :=
  ⟨real_symplectic_fin_one_SL2_homeomorph.symm
    (sl2IwasawaParabolicFactor (real_symplectic_fin_one_SL2_homeomorph g)), by
      rw [rank_one_real_line_parabolic_iff_SL2_upper_triangular]
      have h := sl2IwasawaParabolicFactor_mem
        (real_symplectic_fin_one_SL2_homeomorph g)
      change (sl2IwasawaParabolicFactor
        (real_symplectic_fin_one_SL2_homeomorph g)).val 1 0 = 0 at h
      simpa only [real_symplectic_fin_one_SL2_homeomorph.apply_symm_apply] using
        h⟩

theorem rankOneOriginalParabolicFactor_smooth :
    letI := rankOneSymplecticChartedSpace
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      rankOneOriginalParabolicFactor := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  have hE := rankOneSymplecticSL2_isLocalDiffeomorph.contMDiff
  have hP := sl2IwasawaParabolicFactor_smooth.comp hE
  apply ContMDiff.of_comp_isOpenEmbedding
    rankOneParabolicCoordinates_isOpenEmbedding
  change ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
    (fun g : Matrix.symplecticGroup (Fin 1) ℝ ↦
      ((sl2IwasawaParabolicFactor
          (real_symplectic_fin_one_SL2_homeomorph g)).val 0 0,
        (sl2IwasawaParabolicFactor
          (real_symplectic_fin_one_SL2_homeomorph g)).val 0 1))
  have hC := ((contMDiff_sl2Entry 0 0).comp hP).prodMk
    ((contMDiff_sl2Entry 0 1).comp hP)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hC
  simpa only [Function.comp_def] using hC

theorem rankOneOriginal_smooth_parabolic_compact
    (g : Matrix.symplecticGroup (Fin 1) ℝ) :
    g = (rankOneOriginalParabolicFactor g :
          Matrix.symplecticGroup (Fin 1) ℝ) *
        (rankOneOriginalCompactFactor g :
          Matrix.symplecticGroup (Fin 1) ℝ) := by
  apply real_symplectic_fin_one_SL2_homeomorph.injective
  change real_symplectic_fin_one_SL2_homeomorph g =
    real_symplectic_fin_one_SL2_homeomorph
      (real_symplectic_fin_one_SL2_homeomorph.symm
        (sl2IwasawaParabolicFactor
          (real_symplectic_fin_one_SL2_homeomorph g))) *
    real_symplectic_fin_one_SL2_homeomorph
      ((rankOneSymplecticCircleHom
        (sl2IwasawaAngle
          ((real_symplectic_fin_one_SL2_homeomorph g)⁻¹))).val)⁻¹
  have hrot (z : Circle) :
      real_symplectic_fin_one_SL2_homeomorph
        (rankOneSymplecticCircleHom z).val = sl2CircleRotation z := by
    change real_symplectic_fin_one_SL2_homeomorph
      (real_symplectic_fin_one_SL2_homeomorph.symm
        (sl2CircleRotation z)) = sl2CircleRotation z
    exact real_symplectic_fin_one_SL2_homeomorph.apply_symm_apply _
  rw [real_symplectic_fin_one_SL2_homeomorph.apply_symm_apply,
    map_inv, hrot]
  change real_symplectic_fin_one_SL2_homeomorph g =
    sl2IwasawaParabolicFactor
      (real_symplectic_fin_one_SL2_homeomorph g) *
      (sl2CircleRotation
        (sl2IwasawaAngle
          ((real_symplectic_fin_one_SL2_homeomorph g)⁻¹)))⁻¹
  exact sl2Iwasawa_parabolic_compact _
