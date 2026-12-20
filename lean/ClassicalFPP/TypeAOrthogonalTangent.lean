import ClassicalFPP.OrthogonalAdjointTrace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADeterminantKernelAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothOneParameterSubgroups

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Matrix Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

namespace ClassicalFPP.MatrixNormalization

attribute [local instance] LieRing.ofAssociativeRing

private local instance orthogonalTangentRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "Mat" => Matrix J J ℝ
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "V" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ))
local notation "Iₖ" => 𝓘(ℝ, V)
local notation "Iₘ" => 𝓘(ℝ, Mat)

/-- The differential of the original full orthogonal inclusion identifies its
Lie algebra with the original skew matrices. -/
theorem exists_typeAOrthogonal_matrixLieEquiv (j : J) :
    letI : ChartedSpace V K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    ∃ E : GroupLieAlgebra Iₖ K ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so J ℝ,
      ∀ X, (E X : Mat) = LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) (K).subtype X) := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  letI : CompleteSpace V := FiniteDimensional.complete ℝ _
  letI : FiniteDimensional ℝ (GroupLieAlgebra Iₖ SO) :=
    inferInstanceAs (FiniteDimensional ℝ V)
  letI : FiniteDimensional ℝ (GroupLieAlgebra Iₖ K) :=
    inferInstanceAs (FiniteDimensional ℝ V)
  let H := (GeneralLinearGroup.det.comp (K).subtype).ker
  let i : SO →* K := (H).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J))
  have hi : ContMDiff Iₖ Iₖ ∞ i := contMDiff_typeASpecialOrthogonal_inclusion j
  have hinj : Function.Injective i := by
    intro x y h
    exact Subtype.ext (congrArg (fun k : K ↦ k.val.val) h)
  letI : Finite i.ker := by
    rw [i.ker_eq_bot hinj]
    infer_instance
  let D := LieGroups.homLieHom i hi
  have hD : Function.Injective D := injective_mfderiv_of_finite_ker i hi
  have hdim : Module.finrank ℝ (GroupLieAlgebra Iₖ SO) =
      Module.finrank ℝ (GroupLieAlgebra Iₖ K) := rfl
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := D.toLinearMap)).mp hD
  let F := LieEquiv.ofBijective D ⟨hD, hsurj⟩
  obtain ⟨E₀, hE₀⟩ := exists_specialOrthogonalCayleyLieEquiv_so (J := J)
  let E := F.symm.trans E₀
  let q : SO →* Matˣ := (Matrix.specialOrthogonalGroup J ℝ).subtype.toHomUnits
  have hq : ContMDiff Iₖ Iₘ ∞ q := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialOrthogonalCayley_coe (J := J)
  have hE (Y : GroupLieAlgebra Iₖ SO) :
      (E₀ Y : Mat) = LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) q Y) := by
    have hc := mfderiv_comp_apply_of_eq (I := Iₖ) (I' := Iₘ) (I'' := Iₘ)
      (f := q) (g := (Units.val : Matˣ → Mat)) (x := (1 : SO))
      ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
      (hq.mdifferentiableAt (by simp)) q.map_one Y
    change @Eq Mat _ _ at hc
    have hu := DFunLike.congr_fun
      (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := Mat))
      (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) q Y)
    calc
      _ = (2 : ℝ) • ((show V from Y) : Mat) := hE₀ Y
      _ = mfderiv Iₖ Iₘ (fun s : SO ↦ (s : Mat)) 1 Y :=
        (DFunLike.congr_fun (mfderiv_specialOrthogonalCayley_coe_one (J := J)) Y).symm
      _ = _ := hc.trans hu.symm
  have hcomp : (K).subtype.comp i = q := MonoidHom.ext fun _ ↦ Units.ext rfl
  have hd := LieGroups.homLieDifferential_comp i (K).subtype hi (contMDiff_typeAOrthogonal_subtype j)
  rw [hcomp] at hd
  refine ⟨E, ?_⟩
  intro X
  obtain ⟨Y, rfl⟩ := F.surjective X
  change (E₀ (F.symm (F Y)) : Mat) = _
  rw [F.symm_apply_apply, hE]
  exact congrArg LieGroups.unitsLieAlgebraEquiv (DFunLike.congr_fun hd Y)

theorem trace_typeAOrthogonal_lie_ad (j : J) :
    letI : ChartedSpace V K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    ∀ X : GroupLieAlgebra Iₖ K,
      LinearMap.trace ℝ (GroupLieAlgebra Iₖ K)
        (LieAlgebra.ad ℝ (GroupLieAlgebra Iₖ K) X) = 0 := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  intro X
  obtain ⟨E, _⟩ := exists_typeAOrthogonal_matrixLieEquiv j
  rw [← LinearMap.trace_conj' (LieAlgebra.ad ℝ _ X) E.toLinearEquiv,
    LieAlgebra.conj_ad_apply, trace_orthogonal_ad]

end ClassicalFPP.MatrixNormalization
