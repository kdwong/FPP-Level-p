import ClassicalFPP.SectionFourLemma47DiagonalDifferential
import ClassicalFPP.SectionFourLemma47DiagonalConjugation
import ClassicalFPP.SectionFourLemma47DeterminantLine
import ClassicalFPP.ConnectedLieSubspaces

/-! The rational inclusion of a compact block with the complementary axes fixed. -/

noncomputable section

open Matrix TauCeti.GeneralLinear TauCeti.Comodule LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (e : Fin m ⊕ W ≃ Fin n)
local notation "A" => coordinateHopfAlgebra ℂ m

private def nativeBlockMatrix : Matrix (Fin n) (Fin n) A :=
  Matrix.reindex e e (Matrix.fromBlocks (genericMatrix ℂ m) 0 0 (1 : Matrix W W A))

private theorem nativeBlockMatrix_comul (i j : Fin n) :
    Coalgebra.comul (R := ℂ) (nativeBlockMatrix e i j) =
      ∑ l, nativeBlockMatrix e i l ⊗ₜ[ℂ] nativeBlockMatrix e l j := by
  have h (u v : Fin m) : Coalgebra.comul (R := ℂ) (genericMatrix ℂ m u v) =
      ∑ l, genericMatrix ℂ m u l ⊗ₜ[ℂ] genericMatrix ℂ m l v := by
    have hh := congrArg (fun M ↦ M u v) (map_comul_genericMatrix ℂ m)
    simpa only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using hh
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [← e.sum_comp (fun l ↦ nativeBlockMatrix e (e i) l ⊗ₜ[ℂ] nativeBlockMatrix e l (e j))]
  simp only [Fintype.sum_sum_type, nativeBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp
  · simp
  · simp
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, TensorProduct.zero_tmul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j
        simp [Matrix.one_apply]
        rfl
      · simp [h]
    · intro l _ hl
      simp [Ne.symm hl]
    · simp

omit [Fintype W] in
private theorem nativeBlockMatrix_counit (i j : Fin n) :
    Coalgebra.counit (R := ℂ) (nativeBlockMatrix e i j) = if i = j then 1 else 0 := by
  have h (u v : Fin m) : Coalgebra.counit (R := ℂ) (genericMatrix ℂ m u v) = if u = v then 1 else 0 := by
    have hh := congrArg (fun M ↦ M u v) (map_counit_genericMatrix ℂ m)
    simpa only [Matrix.map_apply, Bialgebra.counitAlgHom_apply, Matrix.one_apply] using hh
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [e.injective.eq_iff, nativeBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · simpa only [Matrix.fromBlocks_apply₁₁, Sum.inl.injEq] using h i j
  · simp
  · simp
  · by_cases h : i = j <;> simp [h]

private def nativeBlockGLCoordinate : coordinateHopfAlgebra ℂ n →ₐc[ℂ] coordinateHopfAlgebra ℂ m :=
  letI := definingMatrixComodule (nativeBlockMatrix e) (nativeBlockMatrix_comul e) (nativeBlockMatrix_counit e)
  coordinateBialgHom (H := A) (Pi.basisFun ℂ (Fin n))

private theorem nativeBlockGLCoordinate_matrix :
    (genericMatrix ℂ n).map (nativeBlockGLCoordinate e) = nativeBlockMatrix e := by
  let _ := definingMatrixComodule (nativeBlockMatrix e) (nativeBlockMatrix_comul e) (nativeBlockMatrix_counit e)
  have h : (genericMatrix ℂ n).map (nativeBlockGLCoordinate e) =
      TauCeti.Comodule.coefficientMatrix (C := A) (Pi.basisFun ℂ (Fin n)) := by
    apply Matrix.ext
    intro i j
    change coordinateBialgHom (H := A) (Pi.basisFun ℂ (Fin n)) (genericMatrix ℂ n i j) = _
    rw [genericMatrix_apply, coordinateBialgHom_X]
  exact h.trans (definingMatrixComodule_coefficients (nativeBlockMatrix e)
    (nativeBlockMatrix_comul e) (nativeBlockMatrix_counit e))

local notation "Bₙ" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "Bₘ" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m

/-- Restriction of original native compact coordinates to an indicated
compact block with the other axes fixed. -/
def lemma47NativeBlockCoordinate : Bₙ →ₐc[ℂ] Bₘ :=
  (lemma47NativeCompactHopfEquiv m).toBialgHom.comp
    ((nativeBlockGLCoordinate e).comp (lemma47NativeCompactHopfEquiv n).symm.toBialgHom)

theorem lemma47NativeBlockCoordinate_matrix :
    ((genericMatrix ℂ n).map (lemma47NativeCompactHopfEquiv n)).map (lemma47NativeBlockCoordinate e) =
      Matrix.reindex e e (Matrix.fromBlocks ((genericMatrix ℂ m).map (lemma47NativeCompactHopfEquiv m)) 0 0
        (1 : Matrix W W Bₘ)) := by
  have h : ((genericMatrix ℂ n).map (lemma47NativeCompactHopfEquiv n)).map (lemma47NativeBlockCoordinate e) =
      ((genericMatrix ℂ n).map (nativeBlockGLCoordinate e)).map (lemma47NativeCompactHopfEquiv m) := by
    apply Matrix.ext
    intro i j
    change lemma47NativeCompactHopfEquiv m (nativeBlockGLCoordinate e
      ((lemma47NativeCompactHopfEquiv n).symm (lemma47NativeCompactHopfEquiv n (genericMatrix ℂ n i j)))) = _
    rw [BialgEquiv.symm_apply_apply]
    rfl
  rw [h, nativeBlockGLCoordinate_matrix]
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [nativeBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp

/-- The point restriction inserts the chosen compact block and fixes
each axis in its complement. -/
theorem lemma47NativeBlockCoordinate_atPoint (p : WithConv (Bₘ →ₐ[ℂ] ℂ)) :
    let q := WithConv.toConv (p.ofConv.comp (lemma47NativeBlockCoordinate e).toAlgHom)
    (((originalNativeSymplecticMatrixCoordinates n).points q).val).submatrix e e =
      Matrix.fromBlocks ((originalNativeSymplecticMatrixCoordinates m).points p).val 0 0
        (1 : Matrix W W ℂ) := by
  let q := WithConv.toConv (p.ofConv.comp (lemma47NativeBlockCoordinate e).toAlgHom)
  change (((originalNativeSymplecticMatrixCoordinates n).points q).val).submatrix e e =
    Matrix.fromBlocks ((originalNativeSymplecticMatrixCoordinates m).points p).val 0 0 (1 : Matrix W W ℂ)
  rw [← lemma47NativeCompactHopfEquiv_atPoint n q, ← lemma47NativeCompactHopfEquiv_atPoint m p]
  change (((((genericMatrix ℂ n).map (lemma47NativeCompactHopfEquiv n)).map
    (lemma47NativeBlockCoordinate e)).map p.ofConv)).submatrix e e = _
  rw [lemma47NativeBlockCoordinate_matrix]
  ext (i | i) (j | j) <;>
    simp [Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.one_apply]

theorem lemma47NativeBlockCoordinate_tangent_matrix (T : AlgebraicGroupLieAlgebra ℂ Bₘ) :
    (originalNativeCompactLieEquiv n) ((originalCompactTangentEquiv n).symm
      (coordinateTangentMap (lemma47NativeBlockCoordinate e) T)) =
      Matrix.reindex e e (Matrix.fromBlocks
        ((originalNativeCompactLieEquiv m) ((originalCompactTangentEquiv m).symm T)) 0 0
        (0 : Matrix W W ℂ)) := by
  rw [← lemma47NativeCompactTangent_matrix, ← lemma47NativeCompactTangent_matrix]
  have h : ((genericMatrix ℂ n).map (lemma47NativeCompactHopfEquiv n)).map
      (tangentFunctional Bₙ (coordinateTangentMap (lemma47NativeBlockCoordinate e) T)) =
      (((genericMatrix ℂ n).map (lemma47NativeCompactHopfEquiv n)).map (lemma47NativeBlockCoordinate e)).map
        (tangentFunctional Bₘ T) := by
    apply Matrix.ext
    intro i j
    change tangentFunctional Bₙ (coordinateTangentMap (lemma47NativeBlockCoordinate e) T)
      (lemma47NativeCompactHopfEquiv n (genericMatrix ℂ n i j)) = _
    rw [coordinateTangentMap_functional]
    rfl
  rw [h, lemma47NativeBlockCoordinate_matrix]
  have hOne : tangentFunctional Bₘ T 1 = 0 := by
    simpa only [pow_zero, Nat.cast_zero, zero_mul] using
      tangentFunctional_groupLike_pow (1 : GroupLike ℂ Bₘ) T 0
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.one_apply, apply_ite, hOne]

open ClassicalFPP.RationalComodule

/-- The original native differential of a restricted rational module
is obtained by inserting the chosen block and setting the complementary
rows and columns to zero. -/
theorem lemma47NativeBlockCoordinate_action {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (X : Matrix (Fin m) (Fin m) ℂ) (v : V) :
    originalCompactMatrixAction m
      (corestrictRationalComodule (lemma47NativeBlockCoordinate e).toCoalgHom c) X v =
      originalCompactMatrixAction n c (Matrix.reindex e e (Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ))) v := by
  let T := originalCompactTangentEquiv m ((originalNativeCompactLieEquiv m).symm X)
  let Y := (originalNativeCompactLieEquiv n) ((originalCompactTangentEquiv n).symm
    (coordinateTangentMap (lemma47NativeBlockCoordinate e) T))
  have hY : Y = Matrix.reindex e e (Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ)) := by
    exact (lemma47NativeBlockCoordinate_tangent_matrix e T).trans (by
      change Matrix.reindex e e (Matrix.fromBlocks
        (originalNativeCompactLieEquiv m ((originalCompactTangentEquiv m).symm
          (originalCompactTangentEquiv m ((originalNativeCompactLieEquiv m).symm X)))) 0 0
        (0 : Matrix W W ℂ)) = _
      rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply])
  rw [← hY]
  change LinearMap.tensorComponent (tangentFunctional Bₘ T)
    (TensorProduct.map LinearMap.id (lemma47NativeBlockCoordinate e).toCoalgHom.toLinearMap (c.coact v)) =
    LinearMap.tensorComponent (tangentFunctional Bₙ
      (originalCompactTangentEquiv n ((originalNativeCompactLieEquiv n).symm Y))) (c.coact v)
  dsimp only [Y]
  rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply, coordinateTangentMap_functional,
    LinearMap.tensorComponent_map, LinearMap.id_apply]

/-- Subspaces invariant under the Lie algebra of an embedded compact
block are invariant under all of its complex points. -/
theorem lemma47NativeBlock_stable_atPoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (U : Submodule ℂ V)
    (hU : ∀ (X : Matrix (Fin m) (Fin m) ℂ) (v : V), v ∈ U →
      originalCompactMatrixAction n c (Matrix.reindex e e (Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ))) v ∈ U)
    (p : WithConv (Bₘ →ₐ[ℂ] ℂ)) (v : V) (hv : v ∈ U) :
    atPoint (p.ofConv.comp (lemma47NativeBlockCoordinate e).toAlgHom) c v ∈ U := by
  let d := corestrictRationalComodule (lemma47NativeBlockCoordinate e).toCoalgHom c
  letI := d
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ Bₘ) :=
    Module.Finite.of_surjective (originalCompactTangentEquiv m).toLinearMap
      (originalCompactTangentEquiv m).surjective
  have h (T : AlgebraicGroupLieAlgebra ℂ Bₘ) (x : V) (hx : x ∈ U) : lieAction V T x ∈ U := by
    let X := originalNativeCompactLieEquiv m ((originalCompactTangentEquiv m).symm T)
    have hX : originalCompactTangentEquiv m ((originalNativeCompactLieEquiv m).symm X) = T := by
      dsimp only [X]
      rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]
    have hh := hU X x hx
    rw [← lemma47NativeBlockCoordinate_action e c X x] at hh
    change LinearMap.tensorComponent (tangentFunctional Bₘ
      (originalCompactTangentEquiv m ((originalNativeCompactLieEquiv m).symm X))) (d.coact x) ∈ U at hh
    rwa [hX] at hh
  let S := lieStableSubcomoduleOfConnected (compactCoordinateAlgebraicPointsSeparate m)
    (compactOriginalCoordinate_connected m) U h
  rw [← pairCoordinate_corestrict_atPoint (lemma47NativeBlockCoordinate e) c p.ofConv v]
  exact S.rid_lTensor_coact_mem p.ofConv.toLinearMap (show v ∈ S from hv)

/-- Invariance under all points of an embedded compact block implies
invariance under its native matrix differential. -/
theorem lemma47NativeBlock_stable_of_points {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (U : Submodule ℂ V)
    (hU : ∀ (p : Bₘ →ₐ[ℂ] ℂ) (v : V), v ∈ U →
      atPoint (p.comp (lemma47NativeBlockCoordinate e).toAlgHom) c v ∈ U)
    (X : Matrix (Fin m) (Fin m) ℂ) (v : V) (hv : v ∈ U) :
    originalCompactMatrixAction n c (Matrix.reindex e e (Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ))) v ∈ U := by
  let d := corestrictRationalComodule (lemma47NativeBlockCoordinate e).toCoalgHom c
  letI := d
  let S := subcomoduleOfAlgebraicPoints (compactCoordinateAlgebraicPointsSeparate m) d U (fun p z hz ↦ by
    rw [pairCoordinate_corestrict_atPoint (lemma47NativeBlockCoordinate e) c p z]
    exact hU p z hz)
  rw [← lemma47NativeBlockCoordinate_action e c X v]
  exact S.rid_lTensor_coact_mem
    (tangentFunctional Bₘ (originalCompactTangentEquiv m ((originalNativeCompactLieEquiv m).symm X))) hv

/-- A scalar differential on the embedded residual block gives the
determinant character on its original complex compact points. -/
theorem lemma47NativeBlockScalarVector_atPoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V) (a : ℕ) (v : V)
    (hv : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction n c (Matrix.reindex e e (Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ))) v =
        ((a : ℂ) * X.trace) • v) (p : WithConv (Bₘ →ₐ[ℂ] ℂ)) :
    atPoint (p.ofConv.comp (lemma47NativeBlockCoordinate e).toAlgHom) c v =
      (((originalNativeSymplecticMatrixCoordinates m).points p).val.det ^ a) • v := by
  let d := corestrictRationalComodule (lemma47NativeBlockCoordinate e).toCoalgHom c
  rw [← pairCoordinate_corestrict_atPoint (lemma47NativeBlockCoordinate e) c p.ofConv v]
  apply lemma47OriginalScalarVector_atPoint m d a v
  exact fun X ↦ (lemma47NativeBlockCoordinate_action e c X v).trans (hv X)

/-- The determinant character of a linear functional on an embedded compact block. -/
theorem lemma47NativeBlockScalarFunctional_atPoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V) (a : ℕ) (f : V →ₗ[ℂ] ℂ)
    (hf : ∀ X : Matrix (Fin m) (Fin m) ℂ, ∀ v,
      f (originalCompactMatrixAction n c (Matrix.reindex e e (Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ))) v) =
        ((a : ℂ) * X.trace) • f v)
    (p : WithConv (Bₘ →ₐ[ℂ] ℂ)) (v : V) :
    f (atPoint (p.ofConv.comp (lemma47NativeBlockCoordinate e).toAlgHom) c v) =
      (((originalNativeSymplecticMatrixCoordinates m).points p).val.det ^ a) • f v := by
  let d := corestrictRationalComodule (lemma47NativeBlockCoordinate e).toCoalgHom c
  rw [← pairCoordinate_corestrict_atPoint (lemma47NativeBlockCoordinate e) c p.ofConv v]
  apply lemma47OriginalScalarFunctional_atPoint m d a f _ p v
  exact fun X z ↦ (congrArg f (lemma47NativeBlockCoordinate_action e c X z)).trans (hf X z)

end ClassicalFPP.SectionFour
