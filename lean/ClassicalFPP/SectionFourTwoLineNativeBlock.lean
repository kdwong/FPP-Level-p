import ClassicalFPP.SectionFourTwoLineRotation
import ClassicalFPP.SectionFourLemma47MatrixBlockPoints
import ClassicalFPP.SectionFourCompactBlockUnits
import ClassicalFPP.SectionFourNativeCompactCurveDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential

/-! The original real two-line compact group in the native block coordinates. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped ContDiff Manifold Matrix.Norms.Operator SpecialOrthogonalCayley TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
local notation "I" => Fin n
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "M" => Matrix I I ℂ
local notation "G" => Matrix.GeneralLinearGroup I ℂ
local notation "K₂" => typeAGeneralLinearOrthogonalSubgroup (Fin 2)
local notation "O₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 2) ℝ)
local notation "I_K" => 𝓘(ℝ, ↥O₂)

private local instance : ChartedSpace ↥O₂ K₂ := typeAOrthogonalChartedSpace (0 : Fin 2)

variable (e : Fin 2 ⊕ L ≃ Fin n)

private def twoLineNativeLinear (e : Fin 2 ⊕ L ≃ Fin n) : M₂ →ₗ[ℝ] M where
  toFun X :=
    (Matrix.fromBlocks (X.map Complex.ofRealHom) 0 0 (0 : Matrix L L ℂ)).submatrix e.symm e.symm
  map_add' X Y := by
    apply Matrix.ext
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.submatrix_apply, Matrix.add_apply]
  map_smul' s X := by
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.submatrix_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

private def twoLineNativeIdentityComplement (e : Fin 2 ⊕ L ≃ Fin n) : M :=
  (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (1 : Matrix L L ℂ)).submatrix e.symm e.symm

/-- Embed the actual orthogonal two-line factor on the specified plane and
act by the identity on its complementary coordinates. -/
def twoLineNativeBlockInclusion (e : Fin 2 ⊕ L ≃ Fin n) : K₂ →* G where
  toFun k := Units.map (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom
    (compactBlockDiagonalUnit (Matrix.GeneralLinearGroup.map Complex.ofRealHom k.val) 1)
  map_one' := by
    apply Units.ext
    change (Matrix.reindexAlgEquiv ℂ ℂ e) (Matrix.fromBlocks
      (Matrix.GeneralLinearGroup.map Complex.ofRealHom 1).val 0 0 (1 : Matrix L L ℂ)) = 1
    rw [map_one, Units.val_one, Matrix.fromBlocks_one, map_one]
  map_mul' g h := by
    apply Units.ext
    change (Matrix.reindexAlgEquiv ℂ ℂ e) (Matrix.fromBlocks
      (Matrix.GeneralLinearGroup.map Complex.ofRealHom (g.val * h.val)).val 0 0 (1 : Matrix L L ℂ)) =
      (Matrix.reindexAlgEquiv ℂ ℂ e)
        (Matrix.fromBlocks (Matrix.GeneralLinearGroup.map Complex.ofRealHom g.val).val 0 0 (1 : Matrix L L ℂ)) *
      (Matrix.reindexAlgEquiv ℂ ℂ e)
        (Matrix.fromBlocks (Matrix.GeneralLinearGroup.map Complex.ofRealHom h.val).val 0 0 (1 : Matrix L L ℂ))
    rw [← map_mul (Matrix.reindexAlgEquiv ℂ ℂ e), Matrix.fromBlocks_multiply,
      map_mul (Matrix.GeneralLinearGroup.map Complex.ofRealHom)]
    simp only [Units.val_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one]

theorem twoLineNativeBlockInclusion_matrix (k : K₂) :
    (twoLineNativeBlockInclusion e k).val =
      (Matrix.fromBlocks (k.val.val.map Complex.ofRealHom) 0 0 (1 : Matrix L L ℂ)).submatrix
        e.symm e.symm := rfl

private theorem twoLineNativeBlockInclusion_affine (k : K₂) :
    (twoLineNativeBlockInclusion e k).val =
      twoLineNativeLinear e k.val.val + twoLineNativeIdentityComplement e := by
  rw [twoLineNativeBlockInclusion_matrix]
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [twoLineNativeLinear, twoLineNativeIdentityComplement, Matrix.submatrix_apply, Matrix.add_apply]

theorem twoLineNativeBlockInclusion_smooth :
    ContMDiff I_K 𝓘(ℝ, M) ∞ (fun k : K₂ ↦ twoLineNativeBlockInclusion e k) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hs : ContMDiff I_K 𝓘(ℝ, M₂) ∞ (fun k : K₂ ↦ k.val.val) :=
    Units.contMDiff_val.comp (contMDiff_typeAOrthogonal_subtype (0 : Fin 2))
  exact (((twoLineNativeLinear e).toContinuousLinearMap.contMDiff.comp hs).add
    contMDiff_const).congr (twoLineNativeBlockInclusion_affine e)

omit [Fintype L] [DecidableEq L] in
private theorem twoLineNativeLinear_generator :
    twoLineNativeLinear e sl2CompactGenerator.val =
      Matrix.single (e (.inl 0)) (e (.inl 1)) (1 : ℂ) -
        Matrix.single (e (.inl 1)) (e (.inl 0)) 1 := by
  have h : sl2CompactGenerator.val.map Complex.ofRealHom =
      (Matrix.single (0 : Fin 2) 1 (1 : ℂ) - Matrix.single 1 0 1) := by
    change (sl2E.val - sl2F.val).map Complex.ofRealHom = _
    rw [sl2E, sl2F, LieAlgebra.SpecialLinear.val_single, LieAlgebra.SpecialLinear.val_single]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.map_apply, Matrix.sub_apply, Matrix.single_apply]
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  change ((Matrix.fromBlocks (sl2CompactGenerator.val.map Complex.ofRealHom) 0 0
    (0 : Matrix L L ℂ)).submatrix e.symm e.symm) (e i) (e j) = _
  rw [h]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.submatrix_apply, Matrix.single_apply, Matrix.sub_apply]

/-- The velocity of the actual two-line compact rotation in native
coordinates has entries one and minus one on its two off-diagonal axes. -/
theorem twoLineNativeBlockInclusion_rotation_hasDerivAt :
    HasDerivAt (fun t ↦ (twoLineNativeBlockInclusion e (twoLineCompactRotation t)).val)
      (Matrix.single (e (.inl 0)) (e (.inl 1)) (1 : ℂ) -
        Matrix.single (e (.inl 1)) (e (.inl 0)) 1) 0 := by
  have h := ((twoLineNativeLinear e).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    sl2Rotation_hasDerivAt_zero).add_const (twoLineNativeIdentityComplement e)
  change HasDerivAt (fun t ↦ twoLineNativeLinear e (sl2Rotation t).val +
      twoLineNativeIdentityComplement e) (twoLineNativeLinear e sl2CompactGenerator.val) 0 at h
  simpa only [twoLineNativeBlockInclusion_affine, twoLineCompactRotation_defining_matrix,
    twoLineNativeLinear_generator] using h

open ClassicalFPP

/-- If the two axes belong to the same block, the orthogonal two-line
factor and its inverse both preserve every block. -/
theorem twoLineNativeBlockInclusion_mem_block {B : Type} (label : I → B)
    (h : label (e (.inl 0)) = label (e (.inl 1))) (k : K₂) :
    (twoLineNativeBlockInclusion e k).val ∈ matrixBlockLie label := by
  change ∀ i j : Fin n, label i ≠ label j → (twoLineNativeBlockInclusion e k).val i j = 0
  intro i j hij
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [twoLineNativeBlockInclusion_matrix]
  rcases i with i | i <;> rcases j with j | j
  · exact (hij (by fin_cases i <;> fin_cases j <;> first | rfl | exact h | exact h.symm)).elim
  · simp [Matrix.submatrix_apply]
  · simp [Matrix.submatrix_apply]
  · have hne : i ≠ j := fun he ↦ hij (congrArg (fun i ↦ label (e (.inr i))) he)
    simp [Matrix.submatrix_apply, hne]


section BlockFactor

variable {B : Type} [Fintype B] [DecidableEq B]

private def twoLineNativeBlockRangeEquiv (label : Fin n → B) :
    matrixBlockPoints label ≃* (matrixBlockPointsEmbedding label).range :=
  MulEquiv.ofBijective (matrixBlockPointsEmbedding label).rangeRestrict
    ⟨fun _ _ he ↦ matrixBlockPointsEmbedding_injective label (congrArg Subtype.val he),
      (matrixBlockPointsEmbedding label).rangeRestrict_surjective⟩

private theorem twoLineNativeBlockInclusion_mem_range (e : Fin 2 ⊕ L ≃ Fin n)
    (label : Fin n → B) (h : label (e (.inl 0)) = label (e (.inl 1))) (k : K₂) :
    twoLineNativeBlockInclusion e k ∈ (matrixBlockPointsEmbedding label).range := by
  exact matrixBlockPointsEmbedding_of_supported label (twoLineNativeBlockInclusion e k)
    (twoLineNativeBlockInclusion_mem_block e label h k) (by
      rw [← map_inv]
      exact twoLineNativeBlockInclusion_mem_block e label h k⁻¹)

/-- The two-line orthogonal group maps into the product of the original
complex block groups through the given pair of axes. -/
def twoLineNativeBlockPointHom (e : Fin 2 ⊕ L ≃ Fin n) (label : Fin n → B)
    (h : label (e (.inl 0)) = label (e (.inl 1))) : K₂ →* matrixBlockPoints label :=
  (twoLineNativeBlockRangeEquiv label).symm.toMonoidHom.comp
    ((twoLineNativeBlockInclusion e).codRestrict (matrixBlockPointsEmbedding label).range
      (twoLineNativeBlockInclusion_mem_range e label h))

theorem twoLineNativeBlockPointHom_apply (e : Fin 2 ⊕ L ≃ Fin n) (label : Fin n → B)
    (h : label (e (.inl 0)) = label (e (.inl 1))) (k : K₂) :
    matrixBlockPointsEmbedding label (twoLineNativeBlockPointHom e label h k) =
      twoLineNativeBlockInclusion e k :=
  congrArg Subtype.val ((twoLineNativeBlockRangeEquiv label).apply_symm_apply
    ⟨twoLineNativeBlockInclusion e k, twoLineNativeBlockInclusion_mem_range e label h k⟩)

end BlockFactor


section BlockConstituent

open ClassicalFPP.RationalComodule WithConv

variable {B : Type} [Fintype B] [DecidableEq B] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]

private local instance (W : Type*) [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W
private local instance (W : Type*) [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

/-- Restriction of a complex block subrepresentation to the actual
orthogonal two-line subgroup. -/
def twoLineBlockConstituentRepresentation
    (e : Fin 2 ⊕ L ≃ Fin n) (label : Fin n → B)
    (h : label (e (.inl 0)) = label (e (.inl 1)))
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (S : Subrepresentation (matrixBlockPointRepresentation label c)) :
    Representation ℂ K₂ S.toSubmodule :=
  S.toRepresentation.comp (twoLineNativeBlockPointHom e label h)

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] in
private theorem twoLineBlockConstituent_orbit
    (e : Fin 2 ⊕ L ≃ Fin n) (label : Fin n → B)
    (h : label (e (.inl 0)) = label (e (.inl 1)))
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (S : Subrepresentation (matrixBlockPointRepresentation label c))
    (k : K₂) (u : S.toSubmodule) :
    (twoLineBlockConstituentRepresentation e label h c S k u : V) =
      atPoint (lemma47NativePointOfMatrix n (twoLineNativeBlockInclusion e k)).ofConv c (u : V) := by
  change atPoint (lemma47NativePointOfMatrix n
    (matrixBlockPointsEmbedding label (twoLineNativeBlockPointHom e label h k))).ofConv c (u : V) = _
  rw [twoLineNativeBlockPointHom_apply]

/-- This actual restriction is smooth. -/
theorem twoLineBlockConstituent_smooth
    (e : Fin 2 ⊕ L ≃ Fin n) (label : Fin n → B)
    (h : label (e (.inl 0)) = label (e (.inl 1)))
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (S : Subrepresentation (matrixBlockPointRepresentation label c)) :
    IsSmoothFiniteRepresentation («I» := I_K) inferInstance
      (twoLineBlockConstituentRepresentation e label h c S) := by
  let κ : K₂ →* WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] ℂ) :=
    (lemma47NativePointOfMatrixHom n).comp (twoLineNativeBlockInclusion e)
  let σ := (pointRepresentation c).comp κ
  have hκ (a : ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) :
      ContMDiff I_K 𝓘(ℝ, ℂ) ∞ (fun k : K₂ ↦ (κ k).ofConv a) :=
    (nativeCompactPoint_contMDiff n a).comp (twoLineNativeBlockInclusion_smooth e)
  exact isSmoothFiniteRepresentation_of_injective_intertwining inferInstance inferInstance σ
    (twoLineBlockConstituentRepresentation e label h c S)
    (isSmoothFiniteRepresentation_of_coordinates I_K κ hκ c)
    S.toSubmodule.subtype Subtype.val_injective (twoLineBlockConstituent_orbit e label h c S)

/-- The imaginary differential of the actual two-line rotation on a
restricted constituent is the native matrix Lie action multiplied by
the imaginary unit. -/
theorem twoLineBlockConstituent_imaginaryDifferential
    (e : Fin 2 ⊕ L ≃ Fin n) (label : Fin n → B)
    (h : label (e (.inl 0)) = label (e (.inl 1)))
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (S : Subrepresentation (matrixBlockPointRepresentation label c)) (u : S.toSubmodule) :
    let τ := twoLineBlockConstituentRepresentation e label h c S
    let hτ := twoLineBlockConstituent_smooth e label h c S
    (imaginaryFiniteRepresentationDifferential inferInstance τ hτ
      (rootCompactGenerator («I» := I_K) twoLineCompactRotation twoLineCompactRotation_geometry.2.1) u : V) =
      Complex.I • originalCompactMatrixAction n c
        (Matrix.single (e (.inl 0)) (e (.inl 1)) (1 : ℂ) -
          Matrix.single (e (.inl 1)) (e (.inl 0)) 1) (u : V) := by
  intro τ hτ
  let γ : ℝ → G := (twoLineNativeBlockInclusion e) ∘ twoLineCompactRotation
  have hγ := (twoLineNativeBlockInclusion_smooth e).comp twoLineCompactRotation_geometry.1
  have hγ₀ : γ 0 = 1 := by
    change twoLineNativeBlockInclusion e (twoLineCompactRotation 0) = 1
    rw [twoLineCompactRotation_geometry.2.1, map_one]
  exact imaginaryFiniteDifferential_eq_nativeCompactCurve n inferInstance τ hτ
    twoLineCompactRotation twoLineCompactRotation_geometry.1 twoLineCompactRotation_geometry.2.1
    γ hγ hγ₀ _ (twoLineNativeBlockInclusion_rotation_hasDerivAt e) c S.toSubmodule.subtype
    (fun t ↦ twoLineBlockConstituent_orbit e label h c S (twoLineCompactRotation t)) u

end BlockConstituent

end ClassicalFPP.SectionFour

