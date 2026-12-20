import ClassicalFPP.SectionFourCentralExteriorRational
import ClassicalFPP.SectionFourOriginalTensorDifferential
import ClassicalFPP.DeterminantDifferential
import ClassicalFPP.RationalFiniteDual
import ClassicalFPP.RationalTwist
import ClassicalFPP.RationalCompactForms
import ClassicalFPP.RationalIsotypicExhaustion
import ClassicalFPP.SectionFourOriginalCompactHighestCriterion
import ClassicalFPP.SectionFourOriginalCompactSemisimple
import ClassicalFPP.SectionFourOriginalCompactRationality
import ClassicalFPP.CompactRealPoints

/-! The two exterior columns of the compact types used in Proposition 4.5. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open AlgebraicGeometry Langlands.AlgebraicGeometry MeasureTheory WithConv
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- The rational compact action on the tensor of the two exterior powers. -/
@[implicit_reducible] def centralNativeExteriorTensor (n a b : ℕ) :
    RationalRepresentation (compactSymplecticCoordinateAlgebra n)
      ((⋀[ℂ]^a (Fin n → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin n → ℂ))) :=
  letI := centralNativeCompactExterior n a
  letI := centralNativeCompactExterior n b
  TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) _ _

private theorem centralNativeExteriorTensor_matrixAction (n a b : ℕ) :
    originalCompactMatrixAction (n + 1) (centralNativeExteriorTensor (n + 1) a b) =
      matrixTensorLieHom (centralExteriorMatrixAction (n + 1) a)
        (centralExteriorMatrixAction (n + 1) b) := by
  let m := n + 1
  rw [← centralNativeCompactExterior_matrixAction m a, ← centralNativeCompactExterior_matrixAction m b]
  let _ := centralNativeCompactExterior m a
  let _ := centralNativeCompactExterior m b
  let _ := centralNativeExteriorTensor m a b
  let W := (⋀[ℂ]^a (Fin m → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin m → ℂ))
  let _ : AddCommGroup W := TensorProduct.addCommGroup
  let _ : Module ℂ W := inferInstanceAs
    (Module ℂ ((⋀[ℂ]^a (Fin m → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin m → ℂ))))
  apply LieHom.ext
  intro Y
  apply TensorProduct.ext'
  intro u w
  rw [matrixTensorLieHom_apply]
  let A := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m
  let t := originalCompactTangentEquiv m ((originalNativeCompactLieEquiv m).symm Y)
  change coactComponent (tangentFunctional A t) (u ⊗ₜ[ℂ] w) = _
  rw [differential_tensor]
  rfl

/-- The sum of the two exterior highest weights of degrees `a` and `b`.
For `b ≤ a` it is the weight of the partition with column lengths `a`, `b`. -/
def exteriorColumnWeight (n a b : ℕ) (i : Fin n) : ℤ :=
  (if i.val < a then 1 else 0) + (if i.val < b then 1 else 0)

/-- Subtracting the determinant weight from the two exterior columns
gives the dual lowest weight, or the dual detecting weight when `s` is
replaced by `s + 1`. -/
theorem exteriorColumnWeight_sub_det {n s b : ℕ} (i : Fin n) :
    exteriorColumnWeight n (s + b) s i - 1 =
      if i.val < s then 1 else if i.val < s + b then 0 else -1 := by
  unfold exteriorColumnWeight
  split_ifs <;> omega

private theorem exteriorTensor_highest_of_shift {n a b : ℕ}
    (ha : a ≤ n + 1) (hb : b ≤ n + 1)
    (c : ℤ)
    (d : RationalRepresentation (compactSymplecticCoordinateAlgebra (n + 1))
      ((⋀[ℂ]^a (Fin (n + 1) → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin (n + 1) → ℂ))))
    (hd : ∀ Y w, originalCompactMatrixAction (n + 1) d Y w =
      matrixTensorLieHom (centralExteriorMatrixAction (n + 1) a)
        (centralExteriorMatrixAction (n + 1) b) Y w + ((c : ℂ) * Y.trace) • w) :
    let m := n + 1
    let t := centralExteriorHighestVector ha ⊗ₜ[ℂ] centralExteriorHighestVector hb
    let ν (i : Fin m) := exteriorColumnWeight m a b i + c
    t ≠ 0 ∧
      (∀ H : matrixDiagonalLie m,
        originalCompactMatrixAction m d H.val t = matrixRowWeight m (fun i ↦ (ν i : ℂ)) H • t) ∧
      ∀ i j : Fin m, i < j → originalCompactMatrixAction m d (Matrix.single i j 1) t = 0 := by
  let m := n + 1
  let W := (⋀[ℂ]^a (Fin m → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin m → ℂ))
  let σ := originalCompactMatrixAction m d
  let ν (i : Fin m) := exteriorColumnWeight m a b i + c
  let A := centralExteriorHighestVector ha
  let B := centralExteriorHighestVector hb
  let t : W := A ⊗ₜ[ℂ] B
  have ht : t ≠ 0 := by
    let C := (Module.Basis.exteriorPower a (Pi.basisFun ℂ (Fin m))).tensorProduct
      (Module.Basis.exteriorPower b (Pi.basisFun ℂ (Fin m)))
    simpa only [C, t, A, B, centralExteriorHighestVector, Module.Basis.tensorProduct_apply'] using
      C.ne_zero (centralExteriorSubset ha, centralExteriorSubset hb)
  have htD (H : matrixDiagonalLie m) :
      σ H.val t = matrixRowWeight m (fun i ↦ (ν i : ℂ)) H • t := by
    have hA := centralExteriorHighestVector_diagonal ha H.val.diag
    have hB := centralExteriorHighestVector_diagonal hb H.val.diag
    rw [H.property.diagonal_diag] at hA hB
    change σ H.val (A ⊗ₜ[ℂ] B) = _
    rw [show σ H.val (A ⊗ₜ[ℂ] B) = _ from hd H.val (A ⊗ₜ[ℂ] B)]
    simp only [matrixTensorLieHom_apply, matrixTensorOperator, LinearMap.add_apply,
      TensorProduct.map_tmul, LinearMap.id_apply]
    change ((exteriorAction H.val.toLin' a A) ⊗ₜ[ℂ] B +
      A ⊗ₜ[ℂ] (exteriorAction H.val.toLin' b B)) + ((c : ℂ) * H.val.trace) • t = _
    rw [hA, hB, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, ← add_smul]
    congr 1
    change (∑ i : Fin m, (if i.val < a then (1 : ℂ) else 0) * H.val i i) +
      (∑ i : Fin m, (if i.val < b then (1 : ℂ) else 0) * H.val i i) +
        (c : ℂ) * H.val.trace =
        ∑ i : Fin m, (ν i : ℂ) * H.val i i
    simp only [ν, exteriorColumnWeight, Int.cast_add, Int.cast_ite,
      Int.cast_zero, Int.cast_one, add_mul, Finset.sum_add_distrib,
      Matrix.trace, Matrix.diag, Finset.mul_sum]
  have htE (i j : Fin m) (hij : i < j) : σ (Matrix.single i j 1) t = 0 := by
    change σ (Matrix.single i j 1) (A ⊗ₜ[ℂ] B) = 0
    rw [show σ (Matrix.single i j 1) (A ⊗ₜ[ℂ] B) = _ from hd _ _]
    simp only [matrixTensorLieHom_apply, matrixTensorOperator, LinearMap.add_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, Matrix.trace_single_eq_of_ne i j (1 : ℂ) hij.ne,
      mul_zero, zero_smul, add_zero]
    change (exteriorAction (Matrix.single i j (1 : ℂ)).toLin' a A) ⊗ₜ[ℂ] B +
      A ⊗ₜ[ℂ] (exteriorAction (Matrix.single i j (1 : ℂ)).toLin' b B) = 0
    rw [centralExteriorHighestVector_upper ha i j hij, centralExteriorHighestVector_upper hb i j hij,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  exact ⟨ht, htD, htE⟩

private theorem original_compact_exterior_tensor_highest_embedding_of_shift {n a b : ℕ}
    (ha : a ≤ n + 1) (hb : b ≤ n + 1)
    (c : ℤ)
    (d : RationalRepresentation (compactSymplecticCoordinateAlgebra (n + 1))
      ((⋀[ℂ]^a (Fin (n + 1) → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin (n + 1) → ℂ))))
    (hd : ∀ Y w, originalCompactMatrixAction (n + 1) d Y w =
      matrixTensorLieHom (centralExteriorMatrixAction (n + 1) a)
        (centralExteriorMatrixAction (n + 1) b) Y w + ((c : ℂ) * Y.trace) • w)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((exteriorColumnWeight (n + 1) a b i + c : ℤ) : ℂ)))) :
    letI := δ.action
    letI := d
    ∃ f : Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1)) (Fin δ.dim → ℂ)
      ((⋀[ℂ]^a (Fin (n + 1) → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin (n + 1) → ℂ))),
      Function.Injective f ∧ ∃ v, v ≠ 0 ∧
        f v = centralExteriorHighestVector ha ⊗ₜ[ℂ] centralExteriorHighestVector hb := by
  let m := n + 1
  let M := Matrix (Fin m) (Fin m) ℂ
  let W := (⋀[ℂ]^a (Fin m → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin m → ℂ))
  let _ := δ.action
  let _ := d
  let _ : AddCommGroup W := TensorProduct.addCommGroup
  let _ : Module ℂ W := inferInstanceAs
    (Module ℂ ((⋀[ℂ]^a (Fin m → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin m → ℂ))))
  let ρ := originalCompactMatrixAction m δ.action
  let σ := originalCompactMatrixAction m d
  let _ : LieRingModule M (Fin δ.dim → ℂ) := LieRingModule.compLieHom _ ρ
  let _ : LieModule ℂ M (Fin δ.dim → ℂ) := LieModule.compLieHom _ ρ
  let _ : LieRingModule M W := LieRingModule.compLieHom W σ
  let _ : LieModule ℂ M W := LieModule.compLieHom W σ
  let _ : LieModule.IsIrreducible ℂ M (Fin δ.dim → ℂ) :=
    originalCompactType_matrixLieIrreducible_algebraic n
      (compactCoordinateAlgebraicPointsSeparate m) δ (compactOriginalCoordinate_connected m)
  let ν (i : Fin m) := exteriorColumnWeight m a b i + c
  have hν : Antitone ν := by
    intro i j hij
    change i.val ≤ j.val at hij
    dsimp [ν, exteriorColumnWeight]
    split_ifs <;> omega
  obtain ⟨v, hv, hD, hE⟩ := originalCompactMatrixAction_hasHighestWeight m δ ν hδ
  let t := centralExteriorHighestVector ha ⊗ₜ[ℂ] centralExteriorHighestVector hb
  obtain ⟨ht, htD, htE⟩ := exteriorTensor_highest_of_shift ha hb c d hd
  have hvD (H : matrixDiagonalLie m) :
      ⁅(H : M), v⁆ = matrixRowWeight m (fun i ↦ (ν i : ℂ)) H • v := by
    have h := hD H.val.diag
    rw [H.property.diagonal_diag] at h
    exact h
  obtain ⟨F, hFv, hF⟩ := matrix_highest_vector_intertwiner ν hν v hv t ht hvD hE htD htE
  have htan := (originalMatrix_intertwines_iff_tangent δ.action d F.toLinearMap).mp F.map_lie
  let C := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m
  let _ : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ C) :=
    Module.Finite.of_surjective (originalCompactTangentEquiv m).toLinearMap
      (originalCompactTangentEquiv m).surjective
  exact ⟨⟨F.toLinearMap, colinear_of_lieIntertwining_of_connected
    (compactCoordinateAlgebraicPointsSeparate m) (compactOriginalCoordinate_connected m)
    F.toLinearMap htan⟩, hF, v, hv, hFv⟩

/-- The irreducible compact type of the sum of the two exterior highest
weights embeds in the rational exterior tensor. The embedding identifies
a highest vector with the tensor of the two coordinate highest wedges. -/
theorem original_compact_exterior_tensor_highest_embedding {n a b : ℕ}
    (ha : a ≤ n + 1) (hb : b ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (exteriorColumnWeight (n + 1) a b i : ℂ)))) :
    letI := δ.action
    letI := centralNativeExteriorTensor (n + 1) a b
    ∃ f : Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1)) (Fin δ.dim → ℂ)
      ((⋀[ℂ]^a (Fin (n + 1) → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin (n + 1) → ℂ))),
      Function.Injective f ∧ ∃ v, v ≠ 0 ∧
        f v = centralExteriorHighestVector ha ⊗ₜ[ℂ] centralExteriorHighestVector hb := by
  refine original_compact_exterior_tensor_highest_embedding_of_shift ha hb 0 _ ?_ δ ?_
  · intro Y w
    rw [centralNativeExteriorTensor_matrixAction, Int.cast_zero, zero_mul, zero_smul, add_zero]
  · simpa only [add_zero] using hδ

/-- The determinant of the defining rational compact representation. -/
def centralNativeDeterminant (n : ℕ) : GroupLike ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) :=
  letI := centralNativeCompactDefining n
  ⟨_, isGroupLikeElem_det_coefficientMatrix (Pi.basisFun ℂ (Fin n))⟩

/-- The exterior tensor tensored with the inverse determinant. -/
@[implicit_reducible] def centralNativeExteriorTensorDetInverse (n a b : ℕ) :
    RationalRepresentation (compactSymplecticCoordinateAlgebra n)
      ((⋀[ℂ]^a (Fin n → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin n → ℂ))) :=
  letI := centralNativeExteriorTensor n a b
  RationalComodule.twist (V := (⋀[ℂ]^a (Fin n → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin n → ℂ)))
    (centralNativeDeterminant n)⁻¹

private theorem centralNativeDeterminant_inverse_differential (n : ℕ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
      (originalCompactTangentEquiv n ((originalNativeCompactLieEquiv n).symm Y))
      ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)) =
      -Y.trace := by
  let C := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
  let D := originalCompactTangentEquiv n ((originalNativeCompactLieEquiv n).symm Y)
  let _ := centralNativeCompactDefining n
  have ht := LinearMap.congr_fun (tangentFunctional_comp_antipode D)
    ((centralNativeDeterminant n : GroupLike ℂ C) : C)
  change tangentFunctional C D ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ C) =
    -tangentFunctional C D ((centralNativeDeterminant n : GroupLike ℂ C) : C) at ht
  rw [ht]
  change -tangentFunctional C D (Matrix.det (coefficientMatrix (C := C) (Pi.basisFun ℂ (Fin n)))) = _
  rw [tangent_det_coefficientMatrix]
  have h := congrArg (fun σ ↦ σ Y) (centralNativeCompactDefining_matrixAction n)
  change coactComponent (tangentFunctional C D) = Y.toLin' at h
  rw [h, Matrix.trace_toLin'_eq]

private theorem centralNativeExteriorTensorDetInverse_matrixAction (n a b : ℕ)
    (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (w : (⋀[ℂ]^a (Fin (n + 1) → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin (n + 1) → ℂ))) :
    originalCompactMatrixAction (n + 1) (centralNativeExteriorTensorDetInverse (n + 1) a b) Y w =
      matrixTensorLieHom (centralExteriorMatrixAction (n + 1) a)
        (centralExteriorMatrixAction (n + 1) b) Y w + (((-1 : ℤ) : ℂ) * Y.trace) • w := by
  let m := n + 1
  let C := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m
  let D := originalCompactTangentEquiv m ((originalNativeCompactLieEquiv m).symm Y)
  let _ := centralNativeExteriorTensor m a b
  have h := differential_twist (centralNativeDeterminant m)⁻¹ D w
  change LinearMap.tensorComponent (tangentFunctional C D)
    ((centralNativeExteriorTensorDetInverse m a b).coact w) = _
  refine h.trans ?_
  rw [centralNativeDeterminant_inverse_differential]
  change originalCompactMatrixAction m (centralNativeExteriorTensor m a b) Y w +
    (-Y.trace) • w = _
  rw [centralNativeExteriorTensor_matrixAction, Int.cast_neg, Int.cast_one, neg_one_mul]

/-- The dual lowest and detecting types, of column lengths `(s+b,s)`
and `(s+b+1,s+1)` respectively, embed after the inverse determinant twist. -/
theorem original_compact_exterior_tensor_detInverse_highest_embedding {n a b : ℕ}
    (ha : a ≤ n + 1) (hb : b ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((exteriorColumnWeight (n + 1) a b i - 1 : ℤ) : ℂ)))) :
    letI := δ.action
    letI := centralNativeExteriorTensorDetInverse (n + 1) a b
    ∃ f : Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1)) (Fin δ.dim → ℂ)
      ((⋀[ℂ]^a (Fin (n + 1) → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin (n + 1) → ℂ))),
      Function.Injective f ∧ ∃ v, v ≠ 0 ∧
        f v = centralExteriorHighestVector ha ⊗ₜ[ℂ] centralExteriorHighestVector hb := by
  refine original_compact_exterior_tensor_highest_embedding_of_shift ha hb (-1) _ ?_ δ
    (by simpa only [sub_eq_add_neg] using hδ)
  exact centralNativeExteriorTensorDetInverse_matrixAction n a b

open scoped CategoryTheory.MonObj in
/-- A nonzero vector in a finite rational compact representation has a
nonzero image under a rational projection to a compact type. -/
private theorem original_compact_projection_ne_zero {m : ℕ} {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (d : RationalRepresentation (compactSymplecticCoordinateAlgebra m) W)
    (t : W) (ht : t ≠ 0) :
    letI := d
    ∃ τ : CompactType (compactSymplecticCoordinateAlgebra m),
      letI := τ.action
      ∃ f : Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) W (Fin τ.dim → ℂ), f t ≠ 0 := by
  classical
  let A := compactSymplecticCoordinateAlgebra m
  let X := Spec (CommRingCat.of A)
  let K₁ := points ℝ X ℝ
  letI : TopologicalSpace K₁ := realPointsTopology X
  letI : T2Space K₁ := realPoints_t2Space X
  letI : IsTopologicalGroup K₁ := realPoints_isTopologicalGroup (G := X)
  letI : CompactSpace K₁ := compactSpace_originalCompactRealPoints m
  letI : MeasurableSpace K₁ := borel K₁
  letI : BorelSpace K₁ := ⟨rfl⟩
  let κ := CompactRealPoints.pointHom A
  let φ := (Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm
  have hκ : SeparatingPointFamily (fun k ↦ (κ k).ofConv) :=
    fun a b h ↦ compactOriginalRealPoints_separating m a b (fun k ↦ by
      have hk := h (φ.symm (WithConv.toConv k))
      change complexPoint A (φ (φ.symm (WithConv.toConv k))).ofConv a =
        complexPoint A (φ (φ.symm (WithConv.toConv k))).ofConv b at hk
      simpa only [MulEquiv.apply_symm_apply] using hk)
  letI := d
  let ρ := (pointRepresentation d).comp κ
  obtain ⟨H, _, hHinv, hHpos⟩ := exists_positive_invariant_form_of_compactPoints κ
    (CompactRealPoints.continuous_evaluation A) d
  by_contra h
  have hk : (⨆ τ : CompactType A, τ.isotypic d) ≤ (H t).ker := by
    refine iSup_le fun τ ↦ ?_
    letI := τ.action
    unfold CompactType.isotypic
    refine iSup_le fun f ↦ ?_
    rintro _ ⟨u, rfl⟩
    let σ := (pointRepresentation τ.action).comp κ
    obtain ⟨p, hp, hpinv, hpos⟩ := exists_positive_invariant_form_of_compactPoints κ
      (CompactRealPoints.continuous_evaluation A) τ.action
    let b := H.compl₂ f.toLinearMap
    let F := restrictionHomEquiv κ hκ τ.action d f
    have hb (k : K₁) (v : W) (w : Fin τ.dim → ℂ) : b (ρ k v) (σ k w) = b v w := by
      change H (ρ k v) (F (σ k w)) = H v (F w)
      rw [F.isIntertwining]
      exact hHinv k v (F w)
    let E := Fin τ.dim → ℂ
    letI core : InnerProductSpace.Core ℂ E := positiveHermitianCore p hp hpos
    letI normed : NormedAddCommGroup E := core.toNormedAddCommGroup
    letI : @InnerProductSpace ℂ E _ normed.toSeminormedAddCommGroup :=
      InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ E)
    let G := pairingIntertwiner ρ σ hpinv b hb
    let g := (restrictionHomEquiv κ hκ d τ.action).symm G
    have hgt : G t = 0 := by
      by_contra hg
      exact h ⟨τ, g, hg⟩
    have he : p (G t) u = H t (f u) := pairingIntertwiner_eval ρ σ hpinv b hb t u
    exact LinearMap.mem_ker.mpr (he.symm.trans (by rw [hgt, map_zero, LinearMap.zero_apply]))
  rw [CompactType.iSup_isotypic_eq_top d (originalCompact_isLinearlyReductive m)] at hk
  have hz : H t t = 0 := LinearMap.mem_ker.mp (hk (Submodule.mem_top (x := t)))
  simpa [hz] using hHpos t ht

/-- The inverse-determinant exterior tensor has a compact constituent
of its highest weight. -/
theorem original_compact_exterior_tensor_detInverse_highest_exists {n a b : ℕ}
    (ha : a ≤ n + 1) (hb : b ≤ n + 1) :
    ∃ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
      (originalNativeCompactWeightData (n + 1)).IsHighestWeight τ
        (originalNativeCompactWeight (n + 1)
          (fun i ↦ ((exteriorColumnWeight (n + 1) a b i - 1 : ℤ) : ℂ))) := by
  let m := n + 1
  let W₁ := ⋀[ℂ]^a (Fin m → ℂ)
  let W₂ := ⋀[ℂ]^b (Fin m → ℂ)
  letI : FiniteDimensional ℂ W₁ := Module.Finite.of_basis ((Pi.basisFun ℂ (Fin m)).exteriorPower a)
  letI : FiniteDimensional ℂ W₂ := Module.Finite.of_basis ((Pi.basisFun ℂ (Fin m)).exteriorPower b)
  let ρ := centralNativeExteriorTensorDetInverse m a b
  let t := centralExteriorHighestVector ha ⊗ₜ[ℂ] centralExteriorHighestVector hb
  let α : Fin m → ℂ := fun i ↦ ((exteriorColumnWeight m a b i - 1 : ℤ) : ℂ)
  obtain ⟨ht, hD, hE⟩ := exteriorTensor_highest_of_shift ha hb (-1) ρ
    (centralNativeExteriorTensorDetInverse_matrixAction n a b)
  letI := ρ
  obtain ⟨τ, f, hf⟩ := original_compact_projection_ne_zero ρ t ht
  letI := τ.action
  have he := (originalMatrix_intertwines_iff_tangent ρ τ.action f.toLinearMap).mpr
    (fun D w ↦ (differential_natural D f w).symm)
  refine ⟨τ, originalCompactType_highest_of_matrix_equations m τ α (f t) hf ?_ ?_⟩
  · intro d
    let D : matrixDiagonalLie m := ⟨Matrix.diagonal d, Matrix.isDiag_diagonal d⟩
    have hd : originalCompactMatrixAction m ρ (Matrix.diagonal d) t = (∑ i, α i * d i) • t := by
      have h := hD D
      change originalCompactMatrixAction m ρ (Matrix.diagonal d) t =
        (∑ i, ((exteriorColumnWeight m a b i + (-1 : ℤ) : ℤ) : ℂ) * (Matrix.diagonal d) i i) • t at h
      simpa only [α, sub_eq_add_neg, Matrix.diagonal_apply_eq] using h
    exact (he (Matrix.diagonal d) t).symm.trans ((congrArg f hd).trans (f.toLinearMap.map_smul _ _))
  · intro X hX
    let M := Matrix (Fin m) (Fin m) ℂ
    letI : LieRingModule M (Fin τ.dim → ℂ) := LieRingModule.compLieHom _
      (originalCompactMatrixAction m τ.action)
    letI : LieModule ℂ M (Fin τ.dim → ℂ) := LieModule.compLieHom _
      (originalCompactMatrixAction m τ.action)
    exact matrix_positive_annihilates_of_units (f t) (fun i j hij ↦
      (he (Matrix.single i j 1) t).symm.trans ((congrArg f (hE i j hij)).trans (map_zero f)))
      ⟨X, (matrixUpperStrictLie_mem_iff m X).mpr hX⟩

end ClassicalFPP.SectionFour
