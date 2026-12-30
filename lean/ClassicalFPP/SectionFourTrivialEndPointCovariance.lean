import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialEndCompactTangent
import ClassicalFPP.SplitSymplecticEndLieCovariance

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {n m : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (e : Fin m ⊕ U ≃ Fin n) (y : Fin n → ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y
local notation "P" => lemma47SplitLeviPair y
local notation "r" => lemma47SplitCompactComplexRestriction y
local notation "s" => (fun _ : Fin n ↦ false)
local notation "σ" => exchangeSignedAxes s
local notation "a" u => endBlockAxes e (Sum.inl u)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "sp" => LieAlgebra.Symplectic.sp (Fin m) ℂ
local notation "Dir" => symmetricMatrices (Fin m)

/-- The defining end compact matrix is the active submatrix of the
native compact point. -/
def endWallActiveMatrix (p : WithConv (B →ₐ[ℂ] ℂ)) : Matrix (Fin m) (Fin m) ℂ :=
  (lemma47SignedWallNativePoint y p).val.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)

/-- The upper symmetric end action is equivariant for the actual
algebraic wall points, with the active compact matrix in the
original native phase. -/
theorem endWall_upper_atPoint
    (hz : ∀ u : Fin m ⊕ Fin m, w y (σ (a u)) = 0)
    (hU : ∀ u : U, y (e (.inr u)) ≠ 0)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (X : Dir) :
    let j := endWallLeviLie e s y hz
    let G := endWallActiveMatrix e y p
    atPoint p.ofConv (P).adjoint (j (upperRightSymmetricLieMap X)) =
      j (upperRightSymmetricLieMap (symmetricCongruence G X)) := by
  intro j G
  let K := (lemma47SplitCompactPointsEquiv y p.ofConv).val
  let E := Matrix.reindexAlgEquiv ℂ ℂ (endBlockAxes e)
  let Q := E.symm K
  let C₀ := Q.toBlocks₁₁
  let C₁ := Q.toBlocks₂₂
  let X₀ := upperRightSymmetricLieMap X
  let X₁ := upperRightSymmetricLieMap (symmetricCongruence G X)
  have hK := (lemma47SplitCompactPointsEquiv y p.ofConv).property.2.2
  change Commute K ((symplecticComplexification
    ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement y)).val.map (algebraMap ℂ ℂ)) at hK
  rw [lemma47ComplexSplitElement_matrix] at hK
  have hsupp := (commute_realDiagonal_iff_support (w y) K).mp hK
  have hinside (u : Fin m ⊕ Fin m) : w y (a u) = 0 := by
    rcases u with u | u <;> simpa [exchangeSignedAxes] using hz _
  have hout (u : U ⊕ U) : w y (endBlockAxes e (.inr u)) ≠ 0 := by
    rcases u with u | u
    · exact hU u
    · exact neg_ne_zero.mpr (hU u)
  have hQ : Q = Matrix.fromBlocks C₀ 0 0 C₁ := by
    ext (u | u) (z | z)
    · rfl
    · exact hsupp _ _ (fun h ↦ hout z (h.symm.trans (hinside u)))
    · exact hsupp _ _ (fun h ↦ hout u (h.trans (hinside z)))
    · rfl
  have hJ : Commute K (Matrix.J (Fin n) ℂ) :=
    scalarSymplectic_compact_commutes_J K
      (SymplecticGroup.mem_iff'.mp (lemma47SplitCompactPointsEquiv y p.ofConv).property.1)
      (lemma47SplitCompactPointsEquiv y p.ofConv).property.2.1
  have hJ₀ : Commute C₀ (Matrix.J (Fin m) ℂ) := by
    let form := Matrix.fromBlocks (Matrix.J (Fin m) ℂ) 0 0 (Matrix.J U ℂ)
    have hform : E form = Matrix.J (Fin n) ℂ := endBlockAxes_form e
    have hcomm : K * E form = E form * K := by rw [hform]; exact hJ.eq
    have hh : Q * form = form * Q := by
      simpa only [map_mul, AlgEquiv.symm_apply_apply] using congrArg E.symm hcomm
    rw [hQ] at hh
    have hm := congrArg Matrix.toBlocks₁₁ hh
    change C₀ * Matrix.J (Fin m) ℂ = Matrix.J (Fin m) ℂ * C₀
    simpa only [form, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.mul_zero, zero_add, add_zero] using hm
  obtain ⟨h21,h22⟩ := lemma47CompactBlocks_relation C₀ hJ₀
  let A := C₀.toBlocks₁₁
  let B₀ := C₀.toBlocks₁₂
  have hc : C₀ = Matrix.fromBlocks A B₀ (-B₀) A := by
    simpa only [h21, h22] using (Matrix.fromBlocks_toBlocks C₀).symm
  have hG : G = A + Complex.I • B₀ := by
    have h := lemma47NativeCompactPhase_matrix (toConv (p.ofConv.comp (r).toAlgHom))
    ext u z
    exact congrFun (congrFun h (e (.inl u))) (e (.inl z))
  have ha (T : sp) : symplecticComplexification (j T).val =
      endSymplecticBlock e (endCayleyLieEquiv.symm T) :=
    endSymplecticBlock_unsigned e (endCayleyLieEquiv.symm T)
  have hblock : C₀ * (endCayleyLieEquiv.symm X₀).val * C₀.transpose =
      (endCayleyLieEquiv.symm X₁).val := by
    have hh : (Matrix.fromBlocks A B₀ (-B₀) A).transpose =
        Matrix.fromBlocks A.transpose (-B₀.transpose) (-(-B₀.transpose)) A.transpose := by
      simp [Matrix.fromBlocks_transpose]
    have hm := endCayley_upper_transport A B₀ A.transpose (-B₀.transpose)
      ((2 : ℂ) • X.val) hh
    let C := endCayleyMatrix (Fin m)
    let C' := endCayleyInverse (Fin m)
    let X' := C₀ * (endCayleyLieEquiv.symm X₀).val * C₀.transpose
    let Y := (endCayleyLieEquiv.symm X₁).val
    have he : C * X' * C' = C * Y * C' := by
      change C * (C₀ * (endCayleyLieEquiv.symm X₀).val * C₀.transpose) * C' =
        C * (endCayleyLieEquiv.symm X₁).val * C'
      rw [← endCayleyLieEquiv_matrix (endCayleyLieEquiv.symm X₁), LieEquiv.apply_symm_apply]
      rw [endCayleyLieEquiv_symm_matrix X₀, hc, hh]
      simpa [X₀,X₁,upperRightSymmetricLieMap_apply,upperRight, hG,
        Matrix.mul_smul,Matrix.smul_mul,symmetricCongruence_val] using hm
    change X' = Y
    have hInv : C' * C = 1 := endCayley_inverse_mul
    have hcancel (Z : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) :
        C' * (C * Z * C') * C = Z := by
      calc
        _ = (C' * C) * Z * (C' * C) := by noncomm_ring
        _ = Z := by rw [hInv, Matrix.one_mul, Matrix.mul_one]
    exact (hcancel X').symm.trans ((congrArg (fun M ↦ C' * M * C) he).trans (hcancel Y))
  have hZ (T : sp) : E.symm (symplecticComplexification (j T).val).val =
      Matrix.fromBlocks (endCayleyLieEquiv.symm T).val 0 0 (0 : Matrix (U ⊕ U) (U ⊕ U) ℂ) := by
    rw [ha]
    exact E.symm_apply_apply _
  have hmat : K * (symplecticComplexification (j X₀).val).val * K.transpose =
      (symplecticComplexification (j X₁).val).val := by
    apply E.symm.injective
    have htranspose : E.symm K.transpose = Q.transpose := by ext i k; rfl
    rw [map_mul, map_mul, htranspose, hZ X₀, hZ X₁]
    change Q * Matrix.fromBlocks (endCayleyLieEquiv.symm X₀).val 0 0 0 * Q.transpose =
      Matrix.fromBlocks (endCayleyLieEquiv.symm X₁).val 0 0 0
    simp only [hQ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hblock]
  have hpoint : atPoint p.ofConv (P).adjoint (j X₀) = j X₁ := by
    apply Subtype.ext
    have h := atPoint_natural p.ofConv (lemma47OriginalSplitLeviLie n y).incl.toLinearMap
      (lemma47SplitLeviPair_adjoint y) (j X₀)
    change atPoint p.ofConv (corestrictRationalComodule (r).toCoalgHom (compactOriginalAdjoint n))
      (j X₀).val = (atPoint p.ofConv (P).adjoint (j X₀)).val at h
    rw [pairCoordinate_corestrict_atPoint] at h
    rw [← h]
    apply symplecticComplexification.injective
    apply Subtype.ext
    let D := compactSymplecticDefiningPoints n
    let k := BialgHom.mapDomain (r) p
    change (symplecticComplexification (atPoint k.ofConv (compactOriginalAdjoint n) (j X₀).val)).val = _
    rw [compactOriginalAdjoint_atPoint n k (j X₀).val]
    have hk : (D k).val.val = K := by
      change (compactSymplecticDefiningPoints n (BialgHom.mapDomain (r) p)).val.val =
        (lemma47SplitCompactPointsEquiv y p.ofConv).val
      rw [compactSymplecticDefiningPoints_matrix, lemma47SplitCompactPointsEquiv_matrix,
        ← lemma47SplitCompactComplexGenericMatrix_restriction, Matrix.map_map]
      rfl
    have ho := (lemma47SplitCompactPointsEquiv y p.ofConv).property.2.1
    have hinv : (D k⁻¹).val.val = K.transpose := by
      have hmul := congrArg (fun g : symplecticComplexCompact (I := Fin n) ↦ g.val.val)
        (mul_inv_cancel (D k))
      change (D k).val.val * ((D k)⁻¹).val.val = 1 at hmul
      rw [hk] at hmul
      calc
        _ = ((D k)⁻¹).val.val :=
          congrArg (fun g : symplecticComplexCompact (I := Fin n) ↦ g.val.val) (map_inv D k)
        _ = (K.transpose * K) * ((D k)⁻¹).val.val := by rw [ho, Matrix.one_mul]
        _ = K.transpose := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    change (D k).val.val * (symplecticComplexification (j X₀).val).val * (D k⁻¹).val.val = _
    rw [hk, hinv]
    exact hmat
  exact hpoint

set_option backward.isDefEq.respectTransparency.types true in
theorem endWall_upper_compactCovariance
    (hz : ∀ u : Fin m ⊕ Fin m, w y (σ (a u)) = 0)
    (hU : ∀ u : U, y (e (.inr u)) ≠ 0)
    (V : Representations P) (p : WithConv (B →ₐ[ℂ] ℂ))
    (X : Dir) (v : V.V) :
    let j := endWallLeviLie e s y hz
    let G := endWallActiveMatrix e y p
    atPoint p.ofConv V.coaction (V.action (j (upperRightSymmetricLieMap X)) v) =
      V.action (j (upperRightSymmetricLieMap (symmetricCongruence G X)))
        (atPoint p.ofConv V.coaction v) := by
  intro j G
  have h : atPoint p.ofConv (P).adjoint (j (upperRightSymmetricLieMap X)) =
      j (upperRightSymmetricLieMap (symmetricCongruence G X)) :=
    endWall_upper_atPoint e y hz hU p X
  exact (V.atPoint_action p.ofConv (j (upperRightSymmetricLieMap X)) v).trans
    (congrArg (fun Y ↦ V.action Y (atPoint p.ofConv V.coaction v)) h)

/-- The upper symmetric direction carries its original rational
compact coaction as a subspace of the adjoint action of the wall. -/
theorem exists_endWall_upper_coaction
    (hz : ∀ u : Fin m ⊕ Fin m, w y (σ (a u)) = 0)
    (hU : ∀ u : U, y (e (.inr u)) ≠ 0) :
    ∃ c : TauCeti.Comodule ℂ B Dir, ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (X : Dir),
      atPoint p.ofConv c X = symmetricCongruence (endWallActiveMatrix e y p) X := by
  let j := endWallLeviLie e s y hz
  let f := j.toLinearMap.comp upperRightSymmetricLieMap
  have hj : Function.Injective j := by
    intro X Y h
    have h' := congrArg (fun X : lemma47OriginalSplitLeviLie n y ↦
      symplecticComplexification X.val) h
    change symplecticComplexification (nativeEndWallLie e s (endCayleyLieEquiv.symm X)) =
      symplecticComplexification (nativeEndWallLie e s (endCayleyLieEquiv.symm Y)) at h'
    rw [endSymplecticBlock_unsigned e, endSymplecticBlock_unsigned e] at h'
    apply endCayleyLieEquiv.symm.injective
    apply Subtype.ext
    ext i k
    have he := congrArg (fun T : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ T.val (a i) (a k)) h'
    rwa [endSymplecticBlock_entry,endSymplecticBlock_entry] at he
  have hf : Function.Injective f := by
    intro X Y h
    have h' := hj h
    apply Subtype.ext
    ext i j
    have hh := congrArg (fun Z : sp ↦ Z.val (.inl i) (.inr j)) h'
    change (2 : ℂ) * X.val i j = (2 : ℂ) * Y.val i j at hh
    exact mul_left_cancel₀ (by norm_num) hh
  letI : TauCeti.Comodule ℂ B (lemma47OriginalSplitLeviLie n y) := (P).adjoint
  let S := subcomoduleOfAlgebraicPoints (lemma47WallCompactAlgebraicPointsSeparate y) (P).adjoint f.range
    (fun p z hz' ↦ by
      obtain ⟨X,rfl⟩ := hz'
      exact ⟨_,(endWall_upper_atPoint e y hz hU (toConv p) X).symm⟩)
  let E : Dir ≃ₗ[ℂ] S := LinearEquiv.ofInjective f hf
  let c := transport S.instComodule E
  letI := S.instComodule
  letI := c
  have hcol : (f.rTensor B).comp c.coact = (P).adjoint.coact.comp f :=
    (S.subtype.comp (transportHom S.instComodule E)).map_coact
  refine ⟨c, fun p X ↦ hf ?_⟩
  exact (atPoint_natural p.ofConv f hcol X).symm.trans (endWall_upper_atPoint e y hz hU p X)

end ClassicalFPP.SectionFour
