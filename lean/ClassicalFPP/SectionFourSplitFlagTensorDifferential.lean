import ClassicalFPP.NormalizedTensorCoefficientDifferential
import ClassicalFPP.SectionFourSplitFlagParabolicEvaluation

/-! Assembly of the normalized differential on the full split inducing tensor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped TensorProduct PiTensorProduct Manifold ContDiff CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2
  finiteDimensionalGroupLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)

variable {n : ℕ} {c : Fin n → ℝ} (F : SplitFlagSmoothScheme c)

local notation "PG" => (F.parabolic : Grp (Over Base))
local notation "L" => lemma47SplitLeviPair c
local notation "N" => lemma47SplitNormalizedData c

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : Smooth (PG).X.hom := F.parabolic_smooth
private local instance : IsAffine (PG).X.left := by
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left

private local instance flagTensorPointTopology (Q : Grp (Over Base)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left

private local instance flagTensorPointSmooth (Q : Grp (Over Base)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ Base) := inferInstanceAs (Smooth Q.X.hom)

private local instance flagTensorPointCharts (Q : Grp (Over Base))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : ChartedSpace (Model Q) (pt ⟶ Q.X) :=
  realPointsChartedSpace Q.X.left

private local instance flagTensorPointLieGroup (Q : Grp (Over Base))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : LieGroup (Chart Q) ∞ (pt ⟶ Q.X) :=
  realPoints_lieGroup Q.X.left

private local instance flagTensorPointT2 (Q : Grp (Over Base))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : T2Space (pt ⟶ Q.X) :=
  realPoints_t2Space Q.X.left

private local instance : NormedAddCommGroup (GroupLieAlgebra (Chart PG) (pt ⟶ (PG).X)) :=
  inferInstanceAs (NormedAddCommGroup (Model PG))
private local instance : NormedSpace ℝ (GroupLieAlgebra (Chart PG) (pt ⟶ (PG).X)) :=
  inferInstanceAs (NormedSpace ℝ (Model PG))
private local instance : CompleteSpace (GroupLieAlgebra (Chart PG) (pt ⟶ (PG).X)) :=
  inferInstanceAs (CompleteSpace (Model PG))
private local instance : FiniteDimensional ℝ (GroupLieAlgebra (Chart PG) (pt ⟶ (PG).X)) :=
  inferInstanceAs (FiniteDimensional ℝ (Model PG))

/-- The normalized differential of the actual real inducing orbit agrees
with the algebraic inducing differential on the full tensor coefficient.
The hypotheses are the factor orbit derivatives and the formula for the
normalized orbit on pure tensors, in the prescribed tensor coordinates. -/
theorem SplitFlagSmoothScheme.tensor_normalizedInducingDifferential
    {J I : Type} [Fintype J] [Fintype I] [DecidableEq I]
    (a : J → ℝ) (t : J → ℂ) (Z : Representations L)
    {V W : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℂ (W i)]
    [∀ i, NormedSpace ℝ (W i)] [∀ i, IsScalarTower ℝ ℂ (W i)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (e : Z.V ≃ₗ[ℂ] (⨂[ℂ] i, V i))
    (B : ContinuousMultilinearMap ℂ W E) (j : ∀ i, V i →ₗ[ℂ] W i)
    (d : ∀ i, lemma47OriginalSplitLeviLie n c →ₗ[ℂ] Module.End ℂ (V i))
    (he : ∀ X z, e (Z.action X z) = piTensorProductDifferential d X (e z))
    (σ : Representation ℂ (pt ⟶ (PG).X) E) (Y : F.RealParabolicLie) :
    let p := lemma47SplitRealParabolicTangent c (F.parabolicRealLieEquiv Y)
    let H := (N).parabolicData.projection p
    let path := fun r : ℝ ↦ F.parabolicRealExp (r • Y)
    let b := tensorCoefficientMap B j
    let u := b.comp e.toLinearMap
    ∀ (_hSmooth : ∀ z, MDifferentiableAt (Chart PG) 𝓘(ℝ, E) (fun q ↦ σ q (u z)) 1)
      (g : ∀ i, ℝ → Module.End ℂ (W i))
      (_hg₀ : ∀ i v, g i 0 (j i v) = j i v)
      (_hg : ∀ i v, HasDerivAt (fun r ↦ g i r (j i v)) (j i (d i H v)) 0)
      (_hσ : ∀ r (v : ∀ i, V i), σ (path r) (b (PiTensorProduct.tprod ℂ v)) =
        (F.normalizationCharacter a t (path r) : ℂ) • B (fun i ↦ g i r (j i (v i)))),
      ∀ z, mvfderiv (Chart PG) (fun q ↦ σ q (u z)) 1 Y =
        u (Z.action H z +
          deriv (fun r : ℝ ↦ (F.normalizationCharacter a t (path r) : ℂ)) 0 • z) := by
  intro p H path b u hSmooth g hg₀ hg hσ z
  let χ (r : ℝ) := (F.normalizationCharacter a t (path r) : ℂ)
  have hχ : HasDerivAt χ
      ((N).halfDensity.differential p + (lemma47SplitDeterminantParameters c a t).differential p) 0 :=
    F.normalization_hasDerivAt a t Y
  have hpath₀ : path 0 = 1 := by simp only [path, zero_smul, F.parabolicRealExp_zero]
  have hχ₀ : χ 0 = 1 := by
    change (F.normalizationCharacter a t (path 0) : ℂ) = 1
    rw [hpath₀, map_one, Units.val_one]
  have hpath : ContMDiff 𝓘(ℝ, ℝ) (Chart PG) ∞ path :=
    contMDiff_lieGroupExp_smul (I := Chart PG) (G := pt ⟶ (PG).X) Y
  have hY : mfderiv 𝓘(ℝ, ℝ) (Chart PG) path 0 (1 : ℝ) = Y :=
    mfderiv_lieGroupExp_smul_zero (I := Chart PG) (G := pt ⟶ (PG).X) Y
  have hSmooth' (v : ⨂[ℂ] i, V i) :
      MDifferentiableAt (Chart PG) 𝓘(ℝ, E) (fun q ↦ σ q (b v)) 1 := by
    obtain ⟨z', rfl⟩ := e.surjective v
    exact hSmooth z'
  have h := mfderiv_normalizedTensorCoefficient_of_curve B j d H σ path Y
    (hpath.mdifferentiableAt (by simp)) hpath₀ hY hSmooth' g χ _ hχ hχ₀ hg₀ hg hσ (e z)
  change mvfderiv (Chart PG) (fun q ↦ σ q (u z)) 1 Y =
    b (piTensorProductDifferential d H (e z)) +
      ((N).halfDensity.differential p + (lemma47SplitDeterminantParameters c a t).differential p) • u z at h
  rw [← he H z] at h
  change _ = u (Z.action H z) +
    ((N).halfDensity.differential p + (lemma47SplitDeterminantParameters c a t).differential p) • u z at h
  rw [map_add, map_smul]
  have hderiv : deriv (fun r : ℝ ↦ (F.normalizationCharacter a t (path r) : ℂ)) 0 =
      (N).halfDensity.differential p + (lemma47SplitDeterminantParameters c a t).differential p :=
    hχ.deriv
  rw [hderiv]
  exact h

end ClassicalFPP.SectionFour
