import ClassicalFPP.RealMatrixComplexification
import ClassicalFPP.TypeABlockAdjointTrace
import ClassicalFPP.SectionFourPlaneParabolic

/-! The line--plane parabolic in the actual real general linear group.

The defining representation identifies its complexified tangent algebra
with the stabilizer of the last coordinate line. Its normalized absolute
determinant character has differential
`x X₂₂ + t (X₀₀ + X₁₁) + (2 X₂₂ - X₀₀ - X₁₁) / 2`.
-/

noncomputable section
open Matrix Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open ClassicalFPP.NormalizedParabolic
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The first Levi factor is the last coordinate line; the second is
the plane spanned by the first two coordinate vectors. -/
def planeBlockIndices : Fin 3 ≃ Fin 1 ⊕ Fin 2 where
  toFun i := if h : i.val < 2 then Sum.inr ⟨i.val, h⟩ else Sum.inl 0
  invFun := Sum.elim (fun _ ↦ 2) Fin.castSucc
  left_inv i := by fin_cases i <;> rfl
  right_inv s := by
    rcases s with a | d
    · fin_cases a; rfl
    · fin_cases d <;> rfl

abbrev planeRealWeights : Fin 3 → ℤ := typeATwoBlockWeights planeBlockIndices

abbrev planeRealParabolicAlgebra : Subalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -planeRealWeights i)

theorem mem_planeRealParabolicAlgebra (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X ∈ planeRealParabolicAlgebra ↔ X 0 2 = 0 ∧ X 1 2 = 0 := by
  change (∀ ⦃i j⦄, -planeRealWeights j < -planeRealWeights i → X i j = 0) ↔ _
  constructor
  · intro h
    exact ⟨h (by decide), h (by decide)⟩
  · rintro ⟨h0, h1⟩ i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [planeRealWeights, typeATwoBlockWeights, planeBlockIndices]

abbrev planeRealParabolicGroup := cocharacterMatrixStabilizer (B := ℝ) planeRealWeights

/-- The actual real parabolic is precisely the stabilizer of the last
coordinate line in the defining real general linear group. -/
theorem mem_planeRealParabolicGroup (g : GL (Fin 3) ℝ) :
    g ∈ planeRealParabolicGroup ↔ g.val 0 2 = 0 ∧ g.val 1 2 = 0 :=
  mem_planeRealParabolicAlgebra g.val

instance planeRealParabolicComplete : CompleteSpace planeRealParabolicAlgebra :=
  FiniteDimensional.complete ℝ _

instance planeRealParabolicLocallyCompact : LocallyCompactSpace planeRealParabolicGroup :=
  locallyCompactSpace_typeAParabolic planeRealWeights

instance planeRealParabolicChart : ChartedSpace planeRealParabolicAlgebra planeRealParabolicGroup :=
  typeAParabolicChartedSpace planeRealWeights

instance planeRealParabolicLie :
    LieGroup 𝓘(ℝ, planeRealParabolicAlgebra) ∞ planeRealParabolicGroup :=
  lieGroup_typeAParabolic planeRealWeights

instance planeRealParabolicLieRegularity :
    LieGroup 𝓘(ℝ, planeRealParabolicAlgebra) (minSmoothness ℝ 3) planeRealParabolicGroup :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "𝔭" => GroupLieAlgebra Iₚ planeRealParabolicGroup

private def planeParabolicComplexInclusion :
    (ℂ ⊗[ℝ] planeRealParabolicAlgebra) →ₗ⁅ℂ⁆ Mat :=
  (realMatrixComplexification (I := Fin 3)).toLieHom.comp
    (complexificationLieHom planeRealParabolicAlgebra.val.toLieHom)

private theorem planeParabolicComplexInclusion_tmul (z : ℂ) (X : planeRealParabolicAlgebra) :
    planeParabolicComplexInclusion (z ⊗ₜ[ℝ] X) = z • realMatrixLieInclusion X.val := by
  change realMatrixComplexification
    (planeRealParabolicAlgebra.val.toLieHom.toLinearMap.baseChange ℂ (z ⊗ₜ[ℝ] X)) = _
  rw [LinearMap.baseChange_tmul, realMatrixComplexification_tmul]
  rfl

private theorem planeParabolicComplexInclusion_mem (Z : ℂ ⊗[ℝ] planeRealParabolicAlgebra) :
    planeParabolicComplexInclusion Z ∈ planeParabolic := by
  induction Z using TensorProduct.induction_on with
  | zero => simpa using planeParabolic.zero_mem
  | add Z Z' hZ hZ' => simpa only [map_add] using planeParabolic.add_mem hZ hZ'
  | tmul z X =>
    rw [planeParabolicComplexInclusion_tmul]
    have hX := (mem_planeRealParabolicAlgebra X.val).mp X.property
    exact ⟨by simp [hX.1], by simp [hX.2]⟩

private def planeParabolicComplexificationMap :
    (ℂ ⊗[ℝ] planeRealParabolicAlgebra) →ₗ⁅ℂ⁆ planeParabolic where
  toLinearMap := planeParabolicComplexInclusion.toLinearMap.codRestrict _
    planeParabolicComplexInclusion_mem
  map_lie' := by intro X Y; apply Subtype.ext; exact planeParabolicComplexInclusion.map_lie X Y

private theorem planeParabolicComplexificationMap_bijective :
    Function.Bijective planeParabolicComplexificationMap := by
  constructor
  · apply (injective_iff_map_eq_zero planeParabolicComplexificationMap).mpr
    intro Z hZ
    let X := complexificationPart Complex.reLm Z
    let Y := complexificationPart Complex.imLm Z
    have he : Z = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y := complexification_eq_parts Z
    have hz : planeParabolicComplexInclusion Z = 0 := congrArg Subtype.val hZ
    rw [he, map_add, planeParabolicComplexInclusion_tmul,
      planeParabolicComplexInclusion_tmul, one_smul] at hz
    have hX : X = 0 := by
      apply Subtype.ext
      ext i j
      have h := congrArg (fun M : Mat ↦ (M i j).re) hz
      simpa [realMatrixLieInclusion, Complex.mul_re] using h
    have hY : Y = 0 := by
      apply Subtype.ext
      ext i j
      have h := congrArg (fun M : Mat ↦ (M i j).im) hz
      simpa [realMatrixLieInclusion, Complex.mul_im] using h
    rw [he, hX, hY, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  · intro Z
    let X : planeRealParabolicAlgebra := ⟨fun i j ↦ (Z.val i j).re,
      (mem_planeRealParabolicAlgebra _).mpr
        ⟨by simp [Z.property.1], by simp [Z.property.2]⟩⟩
    let Y : planeRealParabolicAlgebra := ⟨fun i j ↦ (Z.val i j).im,
      (mem_planeRealParabolicAlgebra _).mpr
        ⟨by simp [Z.property.1], by simp [Z.property.2]⟩⟩
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y, ?_⟩
    apply Subtype.ext
    change planeParabolicComplexInclusion _ = Z.val
    rw [map_add, planeParabolicComplexInclusion_tmul,
      planeParabolicComplexInclusion_tmul, one_smul]
    ext i j
    apply Complex.ext <;> simp [X, Y, realMatrixLieInclusion, Complex.mul_re, Complex.mul_im]

/-- The complexification of the real block triangular matrix algebra. -/
def planeParabolicComplexification :
    (ℂ ⊗[ℝ] planeRealParabolicAlgebra) ≃ₗ⁅ℂ⁆ planeParabolic :=
  LieEquiv.ofBijective planeParabolicComplexificationMap
    planeParabolicComplexificationMap_bijective

private def planeRealParabolicLieEquiv : 𝔭 ≃ₗ⁅ℝ⁆ planeRealParabolicAlgebra :=
  (exists_typeAParabolicLieAlgebraEquiv planeRealWeights).choose

private theorem planeRealParabolicLieEquiv_val (X : 𝔭) :
    (planeRealParabolicLieEquiv X).val =
      LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) (planeRealParabolicGroup).subtype X) :=
  (exists_typeAParabolicLieAlgebraEquiv planeRealWeights).choose_spec X

/-- The defining differential identifies the actual complexified
parabolic tangent algebra with the stabilizer of the last coordinate line. -/
def planeOriginalParabolicLieEquiv : (ℂ ⊗[ℝ] 𝔭) ≃ₗ⁅ℂ⁆ planeParabolic :=
  (complexificationLieEquiv planeRealParabolicLieEquiv).trans planeParabolicComplexification

theorem planeOriginalParabolicLieEquiv_tmul (z : ℂ) (X : 𝔭) :
    (planeOriginalParabolicLieEquiv (z ⊗ₜ[ℝ] X)).val =
      generalLinearMatrixLieEquiv (z ⊗ₜ[ℝ]
        LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) (planeRealParabolicGroup).subtype X) := by
  change planeParabolicComplexInclusion
    (complexificationLieEquiv planeRealParabolicLieEquiv (z ⊗ₜ[ℝ] X)) = _
  rw [complexificationLieEquiv_tmul, planeParabolicComplexInclusion_tmul,
    generalLinearMatrixLieEquiv_tmul, planeRealParabolicLieEquiv_val]

/-- The inclusion of the parabolic is the differential of the actual
group inclusion, under the two defining matrix identifications. -/
theorem planeOriginalParabolicLieEquiv_inclusion :
    planeParabolic.incl.comp planeOriginalParabolicLieEquiv.toLieHom =
      (generalLinearMatrixLieEquiv (I := Fin 3)).toLieHom.comp
        (complexificationLieHom (LieGroups.homLieHom (planeRealParabolicGroup).subtype
          (contMDiff_typeAParabolic_typeAParabolicLevi_subtype planeRealWeights).1)) := by
  apply LieHom.ext
  intro Z
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z Z' hZ hZ' => simpa only [map_add, hZ, hZ']
  | tmul z X => exact planeOriginalParabolicLieEquiv_tmul z X

end ClassicalFPP.SectionFour.RealPlane
