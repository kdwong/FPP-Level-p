import ClassicalFPP.SectionFourPlaneHighestWeight

/-! The actual highest vector in the traceless symmetric matrices. -/

noncomputable section
open scoped Matrix TensorProduct
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] LieRing.ofAssociativeRing

namespace ClassicalFPP.SectionFour.RealPlane

theorem compactLie_preserves_source (X : compactLie) (Y : symmetricTracefree) :
    X.val * Y.val - Y.val * X.val ∈ symmetricTracefree := by
  constructor
  · change (X.val * Y.val - Y.val * X.val).transpose = X.val * Y.val - Y.val * X.val
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      (LieAlgebra.Orthogonal.mem_so (Fin 3) ℂ X.val).mp X.property, Y.property.1]
    simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
    abel
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- The conjugation action of the actual orthogonal Lie algebra on the
traceless symmetric matrices. -/
def sourceLieHom : compactLie →ₗ⁅ℂ⁆ Module.End ℂ symmetricTracefree where
  toFun X :=
    { toFun Y := ⟨X.val * Y.val - Y.val * X.val, compactLie_preserves_source X Y⟩
      map_add' Y Z := by
        apply Subtype.ext
        change X.val * (Y.val + Z.val) - (Y.val + Z.val) * X.val = _
        simp [mul_add, add_mul, sub_add_sub_comm]
      map_smul' c Y := by
        apply Subtype.ext
        change X.val * (c • Y.val) - (c • Y.val) * X.val = c • (X.val * Y.val - Y.val * X.val)
        simp [smul_sub] }
  map_add' X Z := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    change (X.val + Z.val) * Y.val - Y.val * (X.val + Z.val) =
      (X.val * Y.val - Y.val * X.val) + (Z.val * Y.val - Y.val * Z.val)
    noncomm_ring
  map_smul' c X := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    change (c • X.val) * Y.val - Y.val * (c • X.val) = c • (X.val * Y.val - Y.val * X.val)
    simp [smul_sub]
  map_lie' {X Z} := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    change (X.val * Z.val - Z.val * X.val) * Y.val - Y.val * (X.val * Z.val - Z.val * X.val) =
      X.val * (Z.val * Y.val - Y.val * Z.val) - (Z.val * Y.val - Y.val * Z.val) * X.val -
        (Z.val * (X.val * Y.val - Y.val * X.val) - (X.val * Y.val - Y.val * X.val) * Z.val)
    noncomm_ring

instance sourceLieRingModule : LieRingModule compactLie symmetricTracefree :=
  LieRingModule.compLieHom symmetricTracefree sourceLieHom

instance sourceLieModule : LieModule ℂ compactLie symmetricTracefree :=
  LieModule.compLieHom symmetricTracefree sourceLieHom

@[simp] theorem source_lie_val (X : compactLie) (Y : symmetricTracefree) :
    (⁅X, Y⁆ : symmetricTracefree).val = X.val * Y.val - Y.val * X.val := rfl

theorem sourceRotation_eq_toEnd (a b : Fin 3) :
    sourceRotation a b = LieModule.toEnd ℂ compactLie symmetricTracefree (compactRotation a b) := by
  apply LinearMap.ext
  intro Y
  apply Subtype.ext
  rfl

/-- The square of the isotropic vector `(1,i,0)`, regarded as a symmetric
traceless matrix. -/
def sourceHighest : symmetricTracefree :=
  ⟨!![1, Complex.I, 0; Complex.I, -1, 0; 0, 0, 0], by
    constructor
    · ext a b
      fin_cases a <;> fin_cases b <;> simp
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]⟩

theorem cartanH_matrix :
    cartanH.val = !![0, -2 * Complex.I, 0; 2 * Complex.I, 0, 0; 0, 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [cartanH, compactRotation, rotation, Matrix.single, Fin.ext_iff]

theorem raisingE_matrix :
    raisingE.val = !![0, 0, 1; 0, 0, Complex.I; -1, -Complex.I, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [raisingE, compactRotation, rotation, Matrix.single, Fin.ext_iff]

theorem loweringF_matrix :
    loweringF.val = !![0, 0, -1; 0, 0, Complex.I; 1, -Complex.I, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [loweringF, compactRotation, rotation, Matrix.single, Fin.ext_iff]

theorem sourceHighest_primitive : compact_sl2.HasPrimitiveVectorWith sourceHighest (4 : ℂ) := by
  constructor
  · intro h
    have he := congrArg (fun Y : symmetricTracefree ↦ Y.val 0 0) h
    norm_num [sourceHighest] at he
  · apply Subtype.ext
    change cartanH.val * sourceHighest.val - sourceHighest.val * cartanH.val = (4 : ℂ) • sourceHighest.val
    rw [cartanH_matrix]
    simp only [sourceHighest, Matrix.mul_fin_three]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]
  · apply Subtype.ext
    change raisingE.val * sourceHighest.val - sourceHighest.val * raisingE.val = 0
    rw [raisingE_matrix]
    simp only [sourceHighest, Matrix.mul_fin_three]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Complex.I_sq]

/-- The weight-zero coordinate entering the compact evaluation map. -/
def activeCoordinate : symmetricTracefree →ₗ[ℂ] ℂ where
  toFun Y := Y.val 2 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem first_lowering_matrix :
    (⁅loweringF, sourceHighest⁆ : symmetricTracefree).val =
      !![0, 0, 2; 0, 0, 2 * Complex.I; 2, 2 * Complex.I, 0] := by
  simp only [source_lie_val, loweringF_matrix, sourceHighest, Matrix.mul_fin_three]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [Complex.I_sq] <;> ring

theorem second_lowering_matrix :
    (⁅loweringF, ⁅loweringF, sourceHighest⁆⁆ : symmetricTracefree).val =
      !![-4, 0, 0; 0, -4, 0; 0, 0, 8] := by
  rw [source_lie_val, first_lowering_matrix, loweringF_matrix]
  simp only [Matrix.mul_fin_three]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem activeCoordinate_highest : activeCoordinate sourceHighest = 0 := rfl

theorem activeCoordinate_first_lowering : activeCoordinate ⁅loweringF, sourceHighest⁆ = 0 := by
  change (⁅loweringF, sourceHighest⁆ : symmetricTracefree).val 2 2 = 0
  rw [first_lowering_matrix]
  rfl

theorem activeCoordinate_second_lowering :
    activeCoordinate ⁅loweringF, ⁅loweringF, sourceHighest⁆⁆ = 8 := by
  change (⁅loweringF, ⁅loweringF, sourceHighest⁆⁆ : symmetricTracefree).val 2 2 = 8
  rw [second_lowering_matrix]
  rfl

end ClassicalFPP.SectionFour.RealPlane
