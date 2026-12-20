import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.SectionFourTrivialActualEndWall
import ClassicalFPP.SectionFourTrivialWallCompactTangent
import ClassicalFPP.SectionFourLemma47CompactPhase
import ClassicalFPP.SectionFourLemma47NativeBlockCoordinate
import ClassicalFPP.SectionFourTrivialWallCompactRestriction

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open WithConv
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (e : Fin m ⊕ U ≃ Fin n) (y : Fin n → ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y
local notation "P" => lemma47SplitLeviPair y
local notation "r" => lemma47SplitCompactComplexRestriction y
local notation "unsignedAxes" => (fun _ : Fin n ↦ false)
local notation "σ" => exchangeSignedAxes unsignedAxes
local notation:max "endAxis" u:arg => endBlockAxes e (Sum.inl u)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- The end inclusion in unsigned coordinates is extension by zero. -/
theorem endSymplecticBlock_unsigned (X : LieAlgebra.Symplectic.sp (Fin m) ℂ) :
    symplecticComplexification (nativeEndWallLie e unsignedAxes X) = endSymplecticBlock e X := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have hσ (a : Fin n ⊕ Fin n) : σ a = a := by cases a <;> rfl
  have hs (a : Fin n ⊕ Fin n) : exchangeAxisSign unsignedAxes a = 1 := by cases a <;> rfl
  simpa only [hσ, hs, one_mul] using nativeEndWallLie_entry e unsignedAxes X i j

private theorem endWallCompactMatrix_coordinates
    (X : LieAlgebra.Symplectic.sp (Fin m) ℂ) (hX : -X.val.transpose = X.val) :
    let S := (endSymplecticBlock e X).val;
    -S.transpose = S ∧ S.toBlocks₁₁ + Complex.I • S.toBlocks₁₂ =
      exchangeBlockMatrix e (X.val.toBlocks₁₁ + Complex.I • X.val.toBlocks₁₂) := by
  constructor
  ·
    change -(Matrix.reindex (endBlockAxes e) (endBlockAxes e)
      (Matrix.fromBlocks X.val 0 0 (0 : Matrix (U ⊕ U) (U ⊕ U) ℂ))).transpose = _
    rw [Matrix.transpose_reindex]
    change Matrix.reindex (endBlockAxes e) (endBlockAxes e)
      (-(Matrix.fromBlocks X.val 0 0 (0 : Matrix (U ⊕ U) (U ⊕ U) ℂ)).transpose) = _
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hX]
    simp only [Matrix.transpose_zero, neg_zero]
    rfl
  · apply Matrix.ext
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [endSymplecticBlock, exchangeBlockMatrix, endBlockAxes, Equiv.sumSumSumComm,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply]

private theorem exists_wallCompactTangent_nativePhase
    (Y : lemma47OriginalSplitLeviLie n y)
    (hskew : -(symplecticComplexification Y.val).val.transpose =
      (symplecticComplexification Y.val).val) :
    ∃ D : AlgebraicGroupLieAlgebra ℂ B, (P).inclusion D = Y ∧
      originalNativeCompactLieEquiv n
        ((originalCompactTangentEquiv n).symm (coordinateTangentMap r D)) =
      (symplecticComplexification Y.val).val.toBlocks₁₁ +
        Complex.I • (symplecticComplexification Y.val).val.toBlocks₁₂ := by
  obtain ⟨D, hD⟩ := exists_wallCompactTangent_of_skew y Y hskew
  refine ⟨D, hD, ?_⟩
  let T := (originalCompactTangentEquiv n).symm (coordinateTangentMap r D)
  have hT : T.val = Y.val :=
    (originalCompactTangentEquiv_inclusion n T).symm.trans <|
      (congrArg (fun tangent ↦ (originalSymplecticCartanPair n).inclusion tangent)
        ((originalCompactTangentEquiv n).apply_symm_apply (coordinateTangentMap r D))).trans
        (congrArg Subtype.val hD)
  let phase := fun Z ↦ ((originalNativeSymplecticMatrixCoordinates n).lie Z).val.toBlocks₁₁
  calc
    _ = phase T.val :=
      (congrArg (fun Z : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ Z.val.toBlocks₁₁)
        (originalNativeCompactLieEquiv_coordinates n T)).symm
    _ = phase Y.val := congrArg phase hT
    _ = _ := lemma47NativeCompactPhase_lie Y.val hskew

private theorem endWallLeviLie_unsigned_matrix
    (hzero : ∀ u : Fin m ⊕ Fin m, w y (σ (endAxis u)) = 0)
    (X : LieAlgebra.Symplectic.sp (Fin m) ℂ) :
    symplecticComplexification (endWallLeviLie e unsignedAxes y hzero X).val =
      endSymplecticBlock e (endCayleyLieEquiv.symm X) := by
  change symplecticComplexification (nativeEndWallLie e unsignedAxes (endCayleyLieEquiv.symm X)) = _
  exact endSymplecticBlock_unsigned e (endCayleyLieEquiv.symm X)

set_option maxHeartbeats 1300000 in
private theorem endWallCompactTangent_sourcePhase
    (hzero : ∀ u : Fin m ⊕ Fin m, w y (σ (endAxis u)) = 0)
    (X : Matrix (Fin m) (Fin m) ℂ) :
    let Y := endWallLeviLie e unsignedAxes y hzero ⟨compactBlock X, compactBlock_mem_symplectic X⟩;
    let S := (symplecticComplexification Y.val).val;
    -S.transpose = S ∧ S.toBlocks₁₁ + Complex.I • S.toBlocks₁₂ = exchangeBlockMatrix e X := by
  intro Y S
  let X₀ : LieAlgebra.Symplectic.sp (Fin m) ℂ :=
    endCayleyLieEquiv.symm ⟨compactBlock X, compactBlock_mem_symplectic X⟩
  have hS : S = (endSymplecticBlock e X₀).val :=
    congrArg Subtype.val
      (endWallLeviLie_unsigned_matrix e y hzero ⟨compactBlock X, compactBlock_mem_symplectic X⟩)
  have hX₀ : -X₀.val.transpose = X₀.val ∧
      X₀.val.toBlocks₁₁ + Complex.I • X₀.val.toBlocks₁₂ = X := endCayley_compactBlock_native X
  rw [hS]
  obtain ⟨hskew, hphase⟩ := endWallCompactMatrix_coordinates e X₀ hX₀.1
  exact ⟨hskew, hphase.trans (congrArg (exchangeBlockMatrix e) hX₀.2)⟩

set_option maxHeartbeats 1300000 in
/-- In the unsigned source end coordinates, a diagonal compact Lie
matrix is the tangent of the actual algebraic wall compact group.
Its ambient native matrix is extension by zero on the complement. -/
theorem exists_endWallCompactTangent
    (hzero : ∀ u : Fin m ⊕ Fin m, w y (σ (endAxis u)) = 0)
    (X : Matrix (Fin m) (Fin m) ℂ) :
    ∃ D : AlgebraicGroupLieAlgebra ℂ B,
      (P).inclusion D =
        endWallLeviLie e unsignedAxes y hzero ⟨compactBlock X,compactBlock_mem_symplectic X⟩ ∧
      originalNativeCompactLieEquiv n
        ((originalCompactTangentEquiv n).symm (coordinateTangentMap r D)) =
        exchangeBlockMatrix e X := by
  let Y := endWallLeviLie e unsignedAxes y hzero ⟨compactBlock X, compactBlock_mem_symplectic X⟩
  obtain ⟨hskew, hphase⟩ := endWallCompactTangent_sourcePhase e y hzero X
  obtain ⟨D, hD, hnative⟩ := exists_wallCompactTangent_nativePhase y Y hskew
  exact ⟨D, hD, hnative.trans hphase⟩

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) :=
  isKilling_sp

/-- Every native compact matrix on the zero-grade end block extends
to a point of the actual algebraic wall compact group. -/
theorem exists_endWallCompactPoint
    (hz : ∀ i : Fin m, y (e (.inl i)) = 0)
    (u : Matrix.GeneralLinearGroup (Fin m) ℂ) :
    ∃ p : WithConv (B →ₐ[ℂ] ℂ),
      (lemma47SignedWallNativePoint y p).val.submatrix e e =
        Matrix.fromBlocks u.val 0 0 (1 : Matrix U U ℂ) := by
  let q := lemma47NativePointOfMatrix m u
  let W := compactSymplecticDefiningPoints m q
  let E := Matrix.reindexAlgEquiv ℂ ℂ (endBlockAxes e)
  let A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := W.val.val
  let X := E (Matrix.fromBlocks A 0 0 (1 : Matrix (U ⊕ U) (U ⊕ U) ℂ))
  have hform : E (Matrix.fromBlocks (Matrix.J (Fin m) ℂ) 0 0 (Matrix.J U ℂ)) =
      Matrix.J (Fin n) ℂ := endBlockAxes_form e
  have htranspose (M : Matrix ((Fin m ⊕ Fin m) ⊕ (U ⊕ U))
      ((Fin m ⊕ Fin m) ⊕ (U ⊕ U)) ℂ) : (E M).transpose = E M.transpose := by
    ext i j
    rfl
  have hX : X ∈ Matrix.symplecticGroup (Fin n) ℂ := by
    apply SymplecticGroup.mem_iff'.mpr
    rw [← hform]
    change (E _).transpose * E _ * E _ = _
    rw [htranspose, ← map_mul, ← map_mul]
    have hA := SymplecticGroup.mem_iff'.mp W.val.property
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, A, hA]
  have hO : X.transpose * X = 1 := by
    change (E _).transpose * E _ = 1
    rw [htranspose, ← map_mul, ← map_one E]
    have hA := (mem_symplecticComplexCompact_iff W.val).mp W.property
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, A, hA]
  have hC : Commute X ((symplecticComplexification
    ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement y)).val.map (algebraMap ℂ ℂ)) := by
    rw [lemma47ComplexSplitElement_matrix]
    apply (commute_realDiagonal_iff_support (w y) X).mpr
    intro i j hij
    obtain ⟨i,rfl⟩ := (endBlockAxes e).surjective i
    obtain ⟨j,rfl⟩ := (endBlockAxes e).surjective j
    rcases i with i | i <;> rcases j with j | j
    · exfalso
      apply hij
      rcases i with i | i <;> rcases j with j | j <;>
        simp [endBlockAxes,Equiv.sumSumSumComm,OrdinaryInduction.splitDiagonalWeights,hz]
    · simp [X,E,Matrix.reindex_apply,Matrix.submatrix_apply]
    · simp [X,E,Matrix.reindex_apply,Matrix.submatrix_apply]
    · have hne : i ≠ j := fun h ↦ hij (congrArg (w y ∘ endBlockAxes e ∘ Sum.inr) h)
      simp [X,E,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.one_apply_ne hne]
  let p := (lemma47SplitCompactPointsEquiv y).symm ⟨X,hX,hO,hC⟩
  have hp : (compactComplexDefiningMatrix n).map
      (p.comp (lemma47SplitCompactComplexRestriction y).toAlgHom) = X :=
    congrArg Subtype.val ((lemma47SplitCompactPointsEquiv y).apply_symm_apply _)
  have hphase : A.toBlocks₁₁ + Complex.I • A.toBlocks₁₂ = u.val := by
    have h := lemma47NativeCompactPhase_matrix q
    rw [← compactSymplecticDefiningPoints_matrix, lemma47NativePointOfMatrix_apply] at h
    exact h.symm
  refine ⟨toConv p,?_⟩
  change (((originalNativeSymplecticMatrixCoordinates n).points
    (toConv (p.comp (lemma47SplitCompactComplexRestriction y).toAlgHom))).val).submatrix e e = _
  rw [lemma47NativeCompactPhase_matrix,hp]
  ext (i | i) (j | j)
  · simpa [X, E, endBlockAxes, Equiv.sumSumSumComm, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun (congrFun hphase i) j
  all_goals
    simp [X,E,endBlockAxes,Equiv.sumSumSumComm,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,
      Matrix.reindex_apply,Matrix.submatrix_apply, Matrix.one_apply]

/-- The inclusion of the zero-grade end compact block is a morphism
of coordinate Hopf algebras over the original compact group. -/
theorem exists_endWallCompactBlockCoordinate
    (hz : ∀ i : Fin m, y (e (.inl i)) = 0) :
    ∃ q : B →ₐc[ℂ] (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m),
      q.comp r = lemma47NativeBlockCoordinate e := by
  let A := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
  let C := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m
  let φ := lemma47NativeBlockCoordinate e
  let X := (compactComplexDefiningMatrix n).map φ.toAlgHom
  let T := (symplecticComplexification
    ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement y)).val.map (algebraMap ℂ C)
  have hc : Commute X T := by
    ext i j
    apply compactCoordinateAlgebraicPointsSeparate m
    intro p
    let u := (originalNativeSymplecticMatrixCoordinates m).points (toConv p)
    obtain ⟨q,hq⟩ := exists_endWallCompactPoint e y hz u
    have hp := lemma47NativeBlockCoordinate_atPoint e (toConv p)
    have he : q.ofConv.comp (r).toAlgHom = p.comp φ.toAlgHom := by
      apply WithConv.toConv_injective
      apply lemma47NativePoint_injective n
      apply Units.ext
      apply (Matrix.reindexAlgEquiv ℂ ℂ e).symm.injective
      exact hq.trans hp.symm
    have hh := (lemma47SplitCompactPointsEquiv y q.ofConv).property.2.2
    change Commute ((compactComplexDefiningMatrix n).map (q.ofConv.comp (r).toAlgHom))
      ((symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement y)).val.map
        (algebraMap ℂ ℂ)) at hh
    rw [he] at hh
    have hX : X.map p = (compactComplexDefiningMatrix n).map (p.comp φ.toAlgHom) :=
      Matrix.map_map
    have hT : T.map p = (symplecticComplexification
        ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement y)).val.map (algebraMap ℂ ℂ) := by
      ext i j
      exact p.commutes _
    have hh' : (X * T).map p = (T * X).map p := by
      rw [Matrix.map_mul,Matrix.map_mul,hX,hT]
      exact hh.eq
    exact congrFun (congrFun hh' i) j
  exact exists_lemma47SplitCompactBialg_factor y φ hc

/-- The native end block compact inclusion has the precise tangent
used by the end transition. -/
theorem endWallCompactBlockCoordinate_tangent
    (q : B →ₐc[ℂ] (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m))
    (hq : q.comp r = lemma47NativeBlockCoordinate e)
    (hz : ∀ u : Fin m ⊕ Fin m, w y (σ (endAxis u)) = 0)
    (X : Matrix (Fin m) (Fin m) ℂ) :
    (P).inclusion (coordinateTangentMap q
      (originalCompactTangentEquiv m ((originalNativeCompactLieEquiv m).symm X))) =
      endWallLeviLie e unsignedAxes y hz ⟨compactBlock X,compactBlock_mem_symplectic X⟩ := by
  let D := originalCompactTangentEquiv m ((originalNativeCompactLieEquiv m).symm X)
  obtain ⟨T,hT,hmat⟩ := exists_endWallCompactTangent e y hz X
  have hX : originalNativeCompactLieEquiv n ((originalCompactTangentEquiv n).symm
      (coordinateTangentMap (lemma47NativeBlockCoordinate e) D)) = exchangeBlockMatrix e X := by
    rw [lemma47NativeBlockCoordinate_tangent_matrix]
    change Matrix.reindex e e (Matrix.fromBlocks
      (originalNativeCompactLieEquiv m ((originalCompactTangentEquiv m).symm
        ((originalCompactTangentEquiv m) ((originalNativeCompactLieEquiv m).symm X)))) 0 0
        (0 : Matrix U U ℂ)) = exchangeBlockMatrix e X
    rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]
    rfl
  have hn : coordinateTangentMap (lemma47NativeBlockCoordinate e) D = coordinateTangentMap r T :=
    (originalCompactTangentEquiv n).symm.injective
      ((originalNativeCompactLieEquiv n).injective (hX.trans hmat.symm))
  have hT' : coordinateTangentMap q D = T := by
    apply coordinateTangentMap_injective_of_surjective (r)
      (lemma47SplitCompactComplexRestriction_surjective y)
    calc
      _ = coordinateTangentMap (q.comp r) D :=
        (DFunLike.congr_fun (coordinateTangentMap_comp (r) q) D).symm
      _ = _ := (congrArg (fun f ↦ coordinateTangentMap f D) hq).trans hn
  rwa [hT']

end ClassicalFPP.SectionFour
