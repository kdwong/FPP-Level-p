import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import ClassicalFPP.NestedBlockParabolic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) (typeATwoBlockWeights (e))
local notation "L[" e "]" => typeAParabolicLeviSubgroup (typeATwoBlockWeights (e))
local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))

/-- The original first diagonal block, as a submatrix of the original matrix. -/
theorem leviBlocks_fst_apply (e : J ≃ A ⊕ D) (g : P[e]) (i j : A) :
    (leviBlocks e g).1.val i j = g.val.val (e.symm (.inl i)) (e.symm (.inl j)) := by
  have he : typeATwoBlockLeviMulEquiv e (leviBlocks e g) =
      typeAParabolicLeviRetraction (typeATwoBlockWeights e) g :=
    MulEquiv.apply_symm_apply _ _
  have h := congrArg (fun l : L[e] ↦ l.val.val (e.symm (.inl i)) (e.symm (.inl j))) he
  simpa [typeATwoBlockLeviMulEquiv_matrix, typeAParabolicLeviRetraction_apply,
    typeATwoBlockWeights] using h

/-- The original second diagonal block, as a submatrix of the original matrix. -/
theorem leviBlocks_snd_apply (e : J ≃ A ⊕ D) (g : P[e]) (i j : D) :
    (leviBlocks e g).2.val i j = g.val.val (e.symm (.inr i)) (e.symm (.inr j)) := by
  have he : typeATwoBlockLeviMulEquiv e (leviBlocks e g) =
      typeAParabolicLeviRetraction (typeATwoBlockWeights e) g :=
    MulEquiv.apply_symm_apply _ _
  have h := congrArg (fun l : L[e] ↦ l.val.val (e.symm (.inr i)) (e.symm (.inr j))) he
  simpa [typeATwoBlockLeviMulEquiv_matrix, typeAParabolicLeviRetraction_apply,
    typeATwoBlockWeights] using h

/-- Weights two, one and zero on the three original diagonal blocks. -/
def nestedBlockWeights (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (j : J) : ℤ :=
  (e j).elim (fun _ ↦ 2) (typeATwoBlockWeights f)

/-- The flag condition is the outer flag condition together with the inner one. -/
theorem blockTriangular_nestedBlockWeights_iff (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (M : Matrix J J ℝ) :
    M.BlockTriangular (fun i ↦ -nestedBlockWeights e f i) ↔
      M.BlockTriangular (fun i ↦ -typeATwoBlockWeights e i) ∧
        (M.submatrix (e.symm ∘ Sum.inr) (e.symm ∘ Sum.inr)).BlockTriangular
          (fun d ↦ -typeATwoBlockWeights f d) := by
  constructor
  · intro h
    constructor
    · intro i j hij
      obtain ⟨x, rfl⟩ := e.symm.surjective i
      obtain ⟨y, rfl⟩ := e.symm.surjective j
      rcases x with a | d <;> rcases y with a' | d'
      · simp [typeATwoBlockWeights] at hij
      · simp [typeATwoBlockWeights] at hij
      · apply h
        cases hf : f d <;> simp [nestedBlockWeights, typeATwoBlockWeights, hf]
      · simp [typeATwoBlockWeights] at hij
    · intro i j hij
      exact h (by simpa [nestedBlockWeights] using hij)
  · rintro ⟨ho, hi⟩ i j hij
    obtain ⟨x, rfl⟩ := e.symm.surjective i
    obtain ⟨y, rfl⟩ := e.symm.surjective j
    rcases x with a | d <;> rcases y with a' | d'
    · simp [nestedBlockWeights] at hij
    · cases hf : f d' <;> simp [nestedBlockWeights, typeATwoBlockWeights, hf] at hij
    · exact ho (by simp [typeATwoBlockWeights])
    · exact hi (by simpa [nestedBlockWeights] using hij)

theorem nestedBlockFlag_le_outer (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    cocharacterMatrixStabilizer (B := ℝ) (nestedBlockWeights e f) ≤ P[e] :=
  fun g hg ↦ ((blockTriangular_nestedBlockWeights_iff e f g.val).mp hg).1

theorem mem_nestedBlockParabolic_iff_flag (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (g : P[e]) :
    g ∈ nestedBlockParabolic e f ↔
      g.val ∈ cocharacterMatrixStabilizer (B := ℝ) (nestedBlockWeights e f) := by
  have hs : (leviBlocks e g).2.val =
      g.val.val.submatrix (e.symm ∘ Sum.inr) (e.symm ∘ Sum.inr) :=
    Matrix.ext (leviBlocks_snd_apply e g)
  change (leviBlocks e g).2.val.BlockTriangular (fun d ↦ -typeATwoBlockWeights f d) ↔
    g.val.val.BlockTriangular (fun i ↦ -nestedBlockWeights e f i)
  rw [hs, blockTriangular_nestedBlockWeights_iff]
  exact ⟨fun h ↦ ⟨g.property, h⟩, And.right⟩

/-- The identity on the original ambient matrices identifies the nested subgroup
with the parabolic preserving the three-block flag, in their inherited topologies. -/
def nestedBlockFlagEquiv (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    N[e,f] ≃ₜ* cocharacterMatrixStabilizer (B := ℝ) (nestedBlockWeights e f) := by
  let F := fun g : N[e,f] ↦
    (⟨g.val.val, (mem_nestedBlockParabolic_iff_flag e f g.val).mp g.property⟩ :
      cocharacterMatrixStabilizer (B := ℝ) (nestedBlockWeights e f))
  let G := fun g : cocharacterMatrixStabilizer (B := ℝ) (nestedBlockWeights e f) ↦
    (⟨⟨g.val, nestedBlockFlag_le_outer e f g.property⟩,
      (mem_nestedBlockParabolic_iff_flag e f _).mpr g.property⟩ : N[e,f])
  exact
    { toFun := F
      invFun := G
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

theorem nestedBlockFlagEquiv_coe (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (g : N[e,f]) :
    (nestedBlockFlagEquiv e f g).val = g.val.val := rfl

/-- Reindexing the defining coordinates identifies the two flag
stabilizers whenever the reindexing preserves the grading order. -/
def cocharacterMatrixStabilizer_reindex {A D : Type*}
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (e : A ≃ D) (a : A → ℤ) (d : D → ℤ)
    (h : ∀ i j, a i < a j ↔ d (e i) < d (e j)) :
    cocharacterMatrixStabilizer (B := ℝ) a ≃ₜ* cocharacterMatrixStabilizer (B := ℝ) d := by
  let T : GL A ℝ ≃* GL D ℝ := Units.mapEquiv (Matrix.reindexAlgEquiv ℝ ℝ e).toMulEquiv
  have hm (g : GL A ℝ) :
      T g ∈ cocharacterMatrixStabilizer (B := ℝ) d ↔
        g ∈ cocharacterMatrixStabilizer (B := ℝ) a := by
    change (Matrix.reindex e e g.val).BlockTriangular (fun i ↦ -d i) ↔ _
    rw [Matrix.blockTriangular_reindex_iff]
    constructor
    · intro hg i j hij
      exact hg (neg_lt_neg ((h i j).mp (neg_lt_neg_iff.mp hij)))
    · intro hg i j hij
      exact hg (neg_lt_neg ((h i j).mpr (neg_lt_neg_iff.mp hij)))
  have hInv (g : GL D ℝ) : (T.symm g).val = Matrix.reindex e.symm e.symm g.val := by
    obtain ⟨b, rfl⟩ := T.surjective g
    rw [T.symm_apply_apply]
    change b.val = Matrix.reindex e.symm e.symm (Matrix.reindex e e b.val)
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  refine
    { toFun := fun g ↦ ⟨T g.val, (hm g.val).2 g.property⟩
      invFun := fun g ↦ ⟨T.symm g.val, (hm (T.symm g.val)).1 (by
        rw [T.apply_symm_apply]
        exact g.property)⟩
      left_inv := fun g ↦ Subtype.ext (T.symm_apply_apply g.val)
      right_inv := fun g ↦ Subtype.ext (T.apply_symm_apply g.val)
      map_mul' := fun g k ↦ Subtype.ext (T.map_mul g.val k.val)
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · apply continuous_induced_rng.mpr
    change Continuous (fun g : cocharacterMatrixStabilizer (B := ℝ) a ↦ T g.val)
    apply Units.isOpenEmbedding_val.continuous_iff.mpr
    exact (Units.continuous_val.comp continuous_subtype_val).matrix_reindex e e
  · apply continuous_induced_rng.mpr
    change Continuous (fun g : cocharacterMatrixStabilizer (B := ℝ) d ↦ T.symm g.val)
    apply Units.isOpenEmbedding_val.continuous_iff.mpr
    exact ((Units.continuous_val.comp continuous_subtype_val).matrix_reindex e.symm e.symm).congr
      (fun g ↦ (hInv g.val).symm)

end ClassicalFPP.MatrixNormalization
