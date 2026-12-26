import ClassicalFPP.MatrixLeviStages

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 80000

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "n[" e "," f "]" => nestedBlockWeights (e) (f)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "L[" e "]" => typeAParabolicLeviSubgroup m[e]
local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))
local notation "D[" e "," f "]" => ↥(matrixParabolicInLevi m[e] n[e,f])
local notation "Q[" f "]" => GL A ℝ × P[f]
local notation "r[" m "]" => typeAParabolicLeviRetraction (m)

private def stageForward (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : Q[f] →* D[e,f] := by
  let h : Q[f] →* (GL A ℝ × GL D ℝ) :=
    { toFun := fun q ↦ (q.1, q.2.val)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact ((typeATwoBlockLeviMulEquiv e).toMonoidHom.comp h).codRestrict
    (matrixParabolicInLevi m[e] n[e,f]) (fun q ↦
      (nestedBlockFlagEquiv e f (nestedBlockSection e f q)).property)

private theorem stageBackward_mem (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (d : D[e,f]) :
    ((typeATwoBlockLeviMulEquiv e).symm d.val).2 ∈ P[f] := by
  let s : L[e] →* P[e] := Subgroup.inclusion (show L[e] ≤ P[e] from inf_le_left)
  have hg := (mem_nestedBlockParabolic_iff_flag e f (s d.val)).mpr d.property
  change ((typeATwoBlockLeviMulEquiv e).symm (r[m[e]] (s d.val))).2 ∈ P[f] at hg
  have hr := DFunLike.congr_fun (typeAParabolicLeviRetraction_comp_inclusion m[e]) d.val
  change r[m[e]] (s d.val) = d.val at hr
  rwa [hr] at hg

private def stageBackward (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (d : D[e,f]) : Q[f] :=
  (((typeATwoBlockLeviMulEquiv e).symm d.val).1,
    ⟨((typeATwoBlockLeviMulEquiv e).symm d.val).2, stageBackward_mem e f d⟩)

private theorem continuous_stageForward (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    Continuous (stageForward e f) :=
  ((typeATwoBlockLeviHomeomorph e).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private theorem continuous_stageBackward (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    Continuous (stageBackward e f) := by
  have h : Continuous (fun d : D[e,f] ↦ (typeATwoBlockLeviMulEquiv e).symm d.val) :=
    (typeATwoBlockLeviHomeomorph e).symm.continuous.comp continuous_subtype_val
  exact h.fst.prodMk (h.snd.subtype_mk _)

/-- The intermediate parabolic in the original outer Levi, by the original block section. -/
def nestedLeviStageEquiv (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : Q[f] ≃ₜ* D[e,f] where
  toFun := stageForward e f
  invFun := stageBackward e f
  left_inv q := by
    have h := (typeATwoBlockLeviMulEquiv e).symm_apply_apply (q.1, q.2.val)
    apply Prod.ext
    · exact congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.1) h
    · exact Subtype.ext (congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.2) h)
  right_inv d := Subtype.ext ((typeATwoBlockLeviMulEquiv e).apply_symm_apply d.val)
  map_mul' := map_mul (stageForward e f)
  continuous_toFun := continuous_stageForward e f
  continuous_invFun := continuous_stageBackward e f

theorem nestedLeviStageEquiv_coe (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (q : Q[f]) :
    (nestedLeviStageEquiv e f q).val = typeATwoBlockLeviMulEquiv e (q.1,q.2.val) := rfl

/-- The original outer Levi projection with its actual intermediate-parabolic codomain. -/
def nestedLeviStageProjection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : N[e,f] →* D[e,f] :=
  (matrixStageProjection m[e] n[e,f] (nestedBlockFlag_le_outer e f)).comp
    (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom

theorem nestedLeviStageProjection_eq (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    nestedLeviStageProjection e f =
      (nestedLeviStageEquiv e f).toMulEquiv.toMonoidHom.comp (nestedBlockProjection e f) := by
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  exact ((typeATwoBlockLeviMulEquiv e).apply_symm_apply (r[m[e]] g.val)).symm

theorem nestedLeviStageProjection_surjective (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    Function.Surjective (nestedLeviStageProjection e f) :=
  (matrixStageProjection_surjective m[e] n[e,f] (nestedBlockFlag_le_outer e f)).comp
    (nestedBlockFlagEquiv e f).surjective

def nestedLeviStageSecond (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : D[e,f] →* P[f] :=
  (MonoidHom.snd (GL A ℝ) P[f]).comp (nestedLeviStageEquiv e f).symm.toMulEquiv.toMonoidHom

theorem nestedLeviStageSecond_projection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    (nestedLeviStageSecond e f).comp (nestedLeviStageProjection e f) =
      (MonoidHom.snd (GL A ℝ) P[f]).comp (nestedBlockProjection e f) := by
  apply MonoidHom.ext
  intro g
  rw [MonoidHom.comp_apply, DFunLike.congr_fun (nestedLeviStageProjection_eq e f) g]
  change ((nestedLeviStageEquiv e f).symm
    (nestedLeviStageEquiv e f (nestedBlockProjection e f g))).2 = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem nestedLeviStageRetraction_projection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    (matrixStageRetraction m[e] n[e,f]).comp (nestedLeviStageProjection e f) =
      (r[n[e,f]]).comp (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom := by
  have h := matrixStageRetraction_projection m[e] n[e,f] (nestedBlockFlag_le_outer e f)
    (nestedBlockWeights_refines_outer e f)
  simpa only [nestedLeviStageProjection, MonoidHom.comp_assoc] using
    congrArg (fun t ↦ t.comp (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom) h

end ClassicalFPP.MatrixNormalization
