import ClassicalFPP.NestedBlockFlag
import ClassicalFPP.TypeATwoBlockCompactAtlas

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) (typeATwoBlockWeights (e))
local notation "L[" e "]" => typeAParabolicLeviSubgroup (typeATwoBlockWeights (e))
local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))
local notation "K[" X "]" => typeAGeneralLinearOrthogonalSubgroup (X)
local notation "C[" f "]" => ↥(P[f] ⊓ K[D])

theorem leviBlocks_section_of_orthogonal (e : J ≃ A ⊕ D) (g : P[e]) (hg : g.val ∈ K[J]) :
    (typeATwoBlockLeviMulEquiv e (leviBlocks e g)).val = g.val := by
  have hl : g.val ∈ L[e] := by
    have h : g.val ∈ L[e] ⊓ K[J] := by
      rw [← typeAParabolic_inf_orthogonal_eq_levi_inf (typeATwoBlockWeights e)]
      exact ⟨g.property, hg⟩
    exact h.1
  let l : L[e] := ⟨g.val, hl⟩
  have h := DFunLike.congr_fun
    (typeAParabolicLeviRetraction_comp_inclusion (typeATwoBlockWeights e)) l
  change typeAParabolicLeviRetraction (typeATwoBlockWeights e) g = l at h
  have he : typeATwoBlockLeviMulEquiv e (leviBlocks e g) =
      typeAParabolicLeviRetraction (typeATwoBlockWeights e) g :=
    MulEquiv.apply_symm_apply _ _
  exact congrArg Subtype.val (he.trans h)

theorem leviBlocks_mem_orthogonal (e : J ≃ A ⊕ D) (g : P[e]) (hg : g.val ∈ K[J]) :
    (leviBlocks e g).1 ∈ K[A] ∧ (leviBlocks e g).2 ∈ K[D] := by
  apply (typeATwoBlockLeviMulEquiv_mem_orthogonal_iff e _).mp
  rwa [leviBlocks_section_of_orthogonal e g hg]

/-- The full orthogonal intersection of the original three-block flag parabolic. -/
def nestedBlockCompact (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : Subgroup (GL J ℝ) :=
  cocharacterMatrixStabilizer (B := ℝ) (nestedBlockWeights e f) ⊓ K[J]

local notation "C[" e "," f "]" => ↥(nestedBlockCompact (e) (f))

/-- The original compact inclusion into the nested parabolic. -/
def nestedBlockCompactInclusion (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : C[e,f] →* N[e,f] :=
  (nestedBlockFlagEquiv e f).symm.toMulEquiv.toMonoidHom.comp
    (Subgroup.inclusion (show nestedBlockCompact e f ≤
      cocharacterMatrixStabilizer (B := ℝ) (nestedBlockWeights e f) from inf_le_left))

theorem nestedBlockCompactInclusion_coe (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (c : C[e,f]) :
    (nestedBlockCompactInclusion e f c).val.val = c.val := rfl

private def compactBlockForward (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    (K[A] × C[f]) →* C[e,f] := by
  let h : (K[A] × C[f]) →* (GL A ℝ × GL D ℝ) :=
    { toFun := fun q ↦ (q.1.val, q.2.val)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let k := (L[e]).subtype.comp ((typeATwoBlockLeviMulEquiv e).toMonoidHom.comp h)
  exact k.codRestrict (nestedBlockCompact e f) fun q ↦
    ⟨(nestedBlockFlagEquiv e f (nestedBlockSection e f
        (q.1.val, ⟨q.2.val, q.2.property.1⟩))).property,
      (typeATwoBlockLeviMulEquiv_mem_orthogonal_iff e _).mpr
        ⟨q.1.property, q.2.property.2⟩⟩

private def compactBlockBackward (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    C[e,f] → K[A] × C[f] := by
  let r := (nestedBlockProjection e f).comp (nestedBlockCompactInclusion e f)
  have hrO (c : C[e,f]) : (r c).1 ∈ K[A] ∧ (r c).2.val ∈ K[D] :=
    leviBlocks_mem_orthogonal e (nestedBlockCompactInclusion e f c).val c.property.2
  exact fun c ↦
    (⟨(r c).1, (hrO c).1⟩, ⟨(r c).2.val, ⟨(r c).2.property, (hrO c).2⟩⟩)

private theorem compactBlockForward_projection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (q : K[A] × C[f]) :
    nestedBlockProjection e f (nestedBlockCompactInclusion e f (compactBlockForward e f q)) =
      (q.1.val, ⟨q.2.val, q.2.property.1⟩) := by
  change nestedBlockProjection e f
    (nestedBlockSection e f (q.1.val, ⟨q.2.val, q.2.property.1⟩)) = _
  exact nestedBlockProjection_section e f _

private theorem continuous_compactBlockForward (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    Continuous (compactBlockForward e f) :=
  (continuous_subtype_val.comp ((typeATwoBlockLeviHomeomorph e).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))).subtype_mk _

private theorem continuous_compactBlockBackward (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    Continuous (compactBlockBackward e f) := by
  have hinc : Continuous (nestedBlockCompactInclusion e f) :=
    (nestedBlockFlagEquiv e f).symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hr := (continuous_nestedBlockProjection e f).comp hinc
  exact (hr.fst.subtype_mk _).prodMk ((continuous_subtype_val.comp hr.snd).subtype_mk _)

/-- The full compact intersection is the product of the first orthogonal factor
and the original inner parabolic compact intersection. -/
def nestedBlockCompactEquiv (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    (K[A] × C[f]) ≃ₜ* C[e,f] where
  toFun := compactBlockForward e f
  invFun := compactBlockBackward e f
  left_inv q := by
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun p : GL A ℝ × P[f] ↦ p.1)
        (compactBlockForward_projection e f q))
    · exact Subtype.ext (congrArg (fun p : GL A ℝ × P[f] ↦ p.2.val)
        (compactBlockForward_projection e f q))
  right_inv c := Subtype.ext (leviBlocks_section_of_orthogonal e
    (nestedBlockCompactInclusion e f c).val c.property.2)
  map_mul' := map_mul (compactBlockForward e f)
  continuous_toFun := continuous_compactBlockForward e f
  continuous_invFun := continuous_compactBlockBackward e f

theorem nestedBlockCompactEquiv_coe (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (q : K[A] × C[f]) :
    (nestedBlockCompactEquiv e f q).val =
      (typeATwoBlockLeviMulEquiv e (q.1.val, q.2.val)).val := rfl

theorem nestedBlockCompactEquiv_projection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (q : K[A] × C[f]) :
    nestedBlockProjection e f (nestedBlockCompactInclusion e f (nestedBlockCompactEquiv e f q)) =
      (q.1.val, ⟨q.2.val, q.2.property.1⟩) := compactBlockForward_projection e f q

theorem compactSpace_nestedBlockCompact (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    CompactSpace C[e,f] := by
  letI : CompactSpace K[A] := compactSpace_orthogonalAll
  letI : CompactSpace C[f] := compactSpace_twoBlockParabolicCompact f
  exact (nestedBlockCompactEquiv e f).surjective.compactSpace
    (nestedBlockCompactEquiv e f).continuous

end ClassicalFPP.MatrixNormalization
