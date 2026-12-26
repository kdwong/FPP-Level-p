import ClassicalFPP.TypeABlockNormalization

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator ContDiff Manifold

namespace ClassicalFPP.MatrixNormalization

attribute [local instance] locallyCompactSpace_typeAGeneralLinear locallyCompactSpace_typeAParabolic
  secondCountableTopology_typeAGeneralLinear

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) (typeATwoBlockWeights (e))
local notation "L[" e "]" => typeAParabolicLeviSubgroup (typeATwoBlockWeights (e))
local notation "U" => Multiplicative (Matrix A D ℝ)

private def outerSection (e : J ≃ A ⊕ D) : GL A ℝ × GL D ℝ →* P[e] :=
  (Subgroup.inclusion (show L[e] ≤ P[e] from inf_le_left)).comp
    (typeATwoBlockLeviMulEquiv e).toMonoidHom

private theorem blocks_outerSection (e : J ≃ A ⊕ D) (q : GL A ℝ × GL D ℝ) :
    leviBlocks e (outerSection e q) = q := by
  have h := DFunLike.congr_fun
    (typeAParabolicLeviRetraction_comp_inclusion (typeATwoBlockWeights e))
    (typeATwoBlockLeviMulEquiv e q)
  change typeAParabolicLeviRetraction (typeATwoBlockWeights e)
    (Subgroup.inclusion (show L[e] ≤ P[e] from inf_le_left)
      (typeATwoBlockLeviMulEquiv e q)) = typeATwoBlockLeviMulEquiv e q at h
  change (typeATwoBlockLeviMulEquiv e).symm
    (typeAParabolicLeviRetraction (typeATwoBlockWeights e)
      (Subgroup.inclusion (show L[e] ≤ P[e] from inf_le_left)
        (typeATwoBlockLeviMulEquiv e q))) = q
  exact (congrArg (typeATwoBlockLeviMulEquiv e).symm h).trans (MulEquiv.symm_apply_apply _ _)

private def outerRadical (e : J ≃ A ⊕ D) : U →* P[e] :=
  (typeAParabolicLeviRetraction (typeATwoBlockWeights e)).ker.subtype.comp
    (typeATwoBlockParabolicRadicalEquiv e).toMulEquiv.toMonoidHom

private theorem blocks_outerRadical (e : J ≃ A ⊕ D) (X : U) :
    leviBlocks e (outerRadical e X) = 1 := by
  have h := (typeATwoBlockParabolicRadicalEquiv e X).property
  change typeAParabolicLeviRetraction (typeATwoBlockWeights e)
    (typeATwoBlockParabolicRadicalEquiv e X).val = 1 at h
  change (typeATwoBlockLeviMulEquiv e).symm
    (typeAParabolicLeviRetraction (typeATwoBlockWeights e)
      (typeATwoBlockParabolicRadicalEquiv e X).val) = 1
  rw [h, map_one]

private def outerSplit (e : J ≃ A ⊕ D) :
    U × (GL A ℝ × GL D ℝ) ≃ₜ P[e] :=
  ((typeATwoBlockParabolicRadicalEquiv e).toHomeomorph.prodCongr
    (typeATwoBlockLeviHomeomorph e)).trans
      (typeAParabolicSplitHomeomorph (typeATwoBlockWeights e))

private theorem outerSplit_apply (e : J ≃ A ⊕ D) (X : U) (q : GL A ℝ × GL D ℝ) :
    outerSplit e (X,q) = outerRadical e X * outerSection e q := rfl

private theorem blocks_outerSplit (e : J ≃ A ⊕ D) (X : U) (q : GL A ℝ × GL D ℝ) :
    leviBlocks e (outerSplit e (X,q)) = q := by
  rw [outerSplit_apply, map_mul, blocks_outerRadical, blocks_outerSection, one_mul]

private theorem continuous_leviBlocks' (e : J ≃ A ⊕ D) : Continuous (leviBlocks e) :=
  (typeATwoBlockLeviHomeomorph e).symm.continuous.comp
    (continuous_snd.comp (typeAParabolicSplitHomeomorph (typeATwoBlockWeights e)).symm.continuous)

/-- The three-block parabolic inside the original two-block parabolic: the second
diagonal block preserves the subspace specified by the inner partition. -/
def nestedBlockParabolic (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : Subgroup P[e] :=
  (P[f]).comap ((MonoidHom.snd (GL A ℝ) (GL D ℝ)).comp (leviBlocks e))

local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))
local notation "Q[" f "]" => GL A ℝ × P[f]

private def innerEmbedding (f : D ≃ B ⊕ C) : Q[f] →* GL A ℝ × GL D ℝ where
  toFun q := (q.1, q.2.val)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Projection along the original outer unipotent radical. -/
def nestedBlockProjection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : N[e,f] →* Q[f] where
  toFun g := ((leviBlocks e g.val).1, ⟨(leviBlocks e g.val).2, g.property⟩)
  map_one' := by
    apply Prod.ext
    · exact congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.1) (map_one (leviBlocks e))
    · exact Subtype.ext (congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.2) (map_one (leviBlocks e)))
  map_mul' g h := by
    apply Prod.ext
    · exact congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.1) (map_mul (leviBlocks e) g.val h.val)
    · exact Subtype.ext (congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.2) (map_mul (leviBlocks e) g.val h.val))

theorem continuous_nestedBlockProjection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    Continuous (nestedBlockProjection e f) :=
  ((continuous_leviBlocks' e).fst.comp continuous_subtype_val).prodMk
    (((continuous_leviBlocks' e).snd.comp continuous_subtype_val).subtype_mk _)

/-- The actual block-diagonal section with the inner parabolic in the second block. -/
def nestedBlockSection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : Q[f] →* N[e,f] where
  toFun q := ⟨outerSection e (innerEmbedding f q), by
    change (leviBlocks e (outerSection e (innerEmbedding f q))).2 ∈ P[f]
    rw [blocks_outerSection]
    exact q.2.property⟩
  map_one' := Subtype.ext (map_one ((outerSection e).comp (innerEmbedding f)))
  map_mul' q r := Subtype.ext (map_mul ((outerSection e).comp (innerEmbedding f)) q r)

theorem nestedBlockProjection_section (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (q : Q[f]) :
    nestedBlockProjection e f (nestedBlockSection e f q) = q := by
  apply Prod.ext
  · exact congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.1) (blocks_outerSection e (innerEmbedding f q))
  · exact Subtype.ext (congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.2) (blocks_outerSection e (innerEmbedding f q)))

/-- The original rectangular outer radical, with its actual inclusion in the nested parabolic. -/
def nestedBlockRadical (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : U →* N[e,f] where
  toFun X := ⟨outerRadical e X, by
    change (leviBlocks e (outerRadical e X)).2 ∈ P[f]
    rw [blocks_outerRadical]
    exact (P[f]).one_mem⟩
  map_one' := Subtype.ext (map_one (outerRadical e))
  map_mul' X Y := Subtype.ext (map_mul (outerRadical e) X Y)

theorem nestedBlockProjection_radical (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (X : U) :
    nestedBlockProjection e f (nestedBlockRadical e f X) = 1 := by
  apply Prod.ext
  · exact congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.1) (blocks_outerRadical e X)
  · exact Subtype.ext (congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.2) (blocks_outerRadical e X))

/-- Split multiplication for the actual nested matrix parabolic. -/
def nestedBlockSplitHomeomorph (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    U × Q[f] ≃ₜ N[e,f] := by
  let v : U × Q[f] → P[e] := fun z ↦ outerSplit e (z.1, innerEmbedding f z.2)
  have hv (z : U × Q[f]) : v z ∈ nestedBlockParabolic e f := by
    change (leviBlocks e (outerSplit e (z.1, innerEmbedding f z.2))).2 ∈ P[f]
    rw [blocks_outerSplit]
    exact z.2.2.property
  let F : U × Q[f] → N[e,f] := fun z ↦ ⟨v z, hv z⟩
  let G : N[e,f] → U × Q[f] :=
    fun g ↦ (((outerSplit e).symm g.val).1, nestedBlockProjection e f g)
  have hGF : Function.LeftInverse G F := by
    intro z
    apply Prod.ext
    · exact congrArg (fun p : U × (GL A ℝ × GL D ℝ) ↦ p.1) ((outerSplit e).symm_apply_apply (z.1, innerEmbedding f z.2))
    · apply Prod.ext
      · exact congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.1) (blocks_outerSplit e z.1 (innerEmbedding f z.2))
      · exact Subtype.ext (congrArg (fun p : GL A ℝ × GL D ℝ ↦ p.2) (blocks_outerSplit e z.1 (innerEmbedding f z.2)))
  have hFG : Function.RightInverse G F := by
    intro g
    apply Subtype.ext
    change outerSplit e (((outerSplit e).symm g.val).1, leviBlocks e g.val) = g.val
    have h := congrArg (leviBlocks e) ((outerSplit e).apply_symm_apply g.val)
    rw [blocks_outerSplit] at h
    rw [← h]
    exact (outerSplit e).apply_symm_apply g.val
  have hi : Continuous (innerEmbedding (A := A) f) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hF : Continuous F :=
    ((outerSplit e).continuous.comp (continuous_fst.prodMk (hi.comp continuous_snd))).subtype_mk hv
  have hG : Continuous G :=
    (continuous_fst.comp ((outerSplit e).symm.continuous.comp continuous_subtype_val)).prodMk
      (continuous_nestedBlockProjection e f)
  exact
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := hF
      continuous_invFun := hG }

theorem nestedBlockSplitHomeomorph_apply (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (X : U) (q : Q[f]) :
    nestedBlockSplitHomeomorph e f (X,q) = nestedBlockRadical e f X * nestedBlockSection e f q :=
  Subtype.ext (outerSplit_apply e X (innerEmbedding f q))

theorem locallyCompactSpace_nestedBlockParabolic (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    LocallyCompactSpace N[e,f] :=
  (nestedBlockSplitHomeomorph e f).symm.isClosedEmbedding.locallyCompactSpace

theorem secondCountableTopology_nestedBlockParabolic (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    SecondCountableTopology N[e,f] := by
  letI : SecondCountableTopology P[e] := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

end ClassicalFPP.MatrixNormalization
