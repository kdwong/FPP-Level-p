import ClassicalFPP.SectionFourTrivialNativeHighestEquivalence
import ClassicalFPP.SectionFourLemma47DeterminantLine
import ClassicalFPP.SplitSymplecticEndTensorAction
import ClassicalFPP.DeterminantIsotypicUntwist
import ClassicalFPP.SectionFourTrivialWallCompactProduct

noncomputable section

open Matrix LieAlgebra LieModule WithConv Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SplitSymplecticEnd
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

variable {m : ℕ}

local notation "n" => m + 1
local notation "I" => Fin n
local notation "V" => (I → ℂ)
local notation "A" => compactSymplecticCoordinateAlgebra n
local notation "B" => ℂ ⊗[ℝ] A
local notation "Q" => WithConv (B →ₐ[ℂ] ℂ)
local notation "M" => Matrix I I ℂ
local notation "N" => originalNativeSymplecticMatrixCoordinates n
local notation "C" => coordinateCovectorEquiv («I» := I)
local notation "base" => centralNativeCompactDefining n
local notation "χ" => centralNativeDeterminant n

/-- The rational defining and dual defining modules, twisted by the
native determinant character. The Boolean parameter selects the
defining module when true. -/
def endNativeCompactType (a : ℕ) (raised : Bool) : RationalRepresentation A V :=
  let d := if raised then base else
    transport (finiteDual base (compactCoordinateAlgebraicPointsSeparate n)) C
  letI := d
  twist («V» := V) (χ ^ a)

set_option maxHeartbeats 450000 in
theorem endNativeCompactType_atPoint (a : ℕ) (raised : Bool) (p : Q) (v : V) :
    atPoint p.ofConv (endNativeCompactType a raised) v =
      ((N).points p).val.det ^ a •
        (if raised then ((N).points p).val *ᵥ v
          else (((N).points p)⁻¹).val.transpose *ᵥ v) := by
  let d := finiteDual base (compactCoordinateAlgebraicPointsSeparate n)
  have hdual : atPoint p.ofConv (transport d C) v =
      (((N).points p)⁻¹).val.transpose *ᵥ v := by
    letI := d
    letI := transport d C
    have h := atPoint_natural p.ofConv (C).toLinearMap (transportHom d C).map_coact v
    apply (C).injective
    refine h.symm.trans ?_
    apply LinearMap.ext
    intro u
    have hinv : (N).points (p⁻¹) = ((N).points p)⁻¹ := map_inv (N).points p
    rw [finiteDual_atPoint, centralNativeCompactDefining_atPoint_native, hinv]
    simp only [LinearEquiv.coe_coe, coordinateCovectorEquiv_apply, coordinateCovector_apply,
      Matrix.mulVecLin_apply]
    let X : M := (((N).points p)⁻¹).val
    change v ⬝ᵥ (X *ᵥ u) = (X.transpose *ᵥ v) ⬝ᵥ u
    rw [dotProduct_comm (X.transpose *ᵥ v) u, Matrix.dotProduct_transpose_mulVec X u v]
  have hdet : p.ofConv (((χ ^ a : GroupLike ℂ B) : B)) = ((N).points p).val.det ^ a := by
    rw [GroupLike.val_pow, map_pow, nativeDeterminant_atPoint]
  cases raised
  · exact (twist_atPoint (χ ^ a) (transport d C) p.ofConv v).trans (by
      rw [hdet, hdual, if_neg Bool.false_ne_true])
  · exact (twist_atPoint (χ ^ a) base p.ofConv v).trans (by
      rw [hdet, centralNativeCompactDefining_atPoint_native, Matrix.mulVecLin_apply, if_pos rfl])

/-- Relabeling native end axes induces the same relabeling on the
defining and dual defining coefficient spaces. -/
theorem endNativeCompactType_reindex (a : ℕ) (raised : Bool) (g : I ≃ I)
    (x : Matrix.GeneralLinearGroup I ℂ) (v : V) :
    let y := Units.map (Matrix.reindexAlgEquiv ℂ ℂ g).toMonoidHom x
    atPoint (lemma47NativePointOfMatrix n y).ofConv (endNativeCompactType a raised) (v ∘ g.symm) =
      (atPoint (lemma47NativePointOfMatrix n x).ofConv (endNativeCompactType a raised) v) ∘ g.symm := by
  intro y
  have hm (X : M) :
      Matrix.reindex g g X *ᵥ (v ∘ g.symm) = (X *ᵥ v) ∘ g.symm := by
    ext i
    change (∑ j, X (g.symm i) (g.symm j) * v (g.symm j)) = ∑ j, X (g.symm i) j * v j
    exact g.symm.sum_comp (fun j : I ↦ X (g.symm i) j * v j)
  have hdet : y.val.det = x.val.det := Matrix.det_reindex_self g x.val
  have hi : (y⁻¹).val.transpose = Matrix.reindex g g (x⁻¹).val.transpose := by
    change (Matrix.reindex g g (x⁻¹).val).transpose = _
    exact Matrix.transpose_reindex _ _ _
  rw [endNativeCompactType_atPoint, endNativeCompactType_atPoint,
    lemma47NativePointOfMatrix_apply, lemma47NativePointOfMatrix_apply, hdet]
  cases raised
  · simp only [Bool.false_eq_true, if_false, hi, hm]
    rfl
  · simp only [if_true, show y.val = Matrix.reindex g g x.val from rfl, hm]
    rfl

/-- The two end types have the same action on evaluation at the
active axis for every compact point of the fine stabilizer. -/
theorem endNativeCompactType_axis_same (a : ℕ) (i : I)
    (g : Matrix.GeneralLinearGroup I ℂ)
    (hrow : ∀ j, j ≠ i → g.val i j = 0)
    (hcol : ∀ j, j ≠ i → g.val j i = 0)
    (hi : g.val i i * g.val i i = 1)
    (v : V) :
    atPoint (lemma47NativePointOfMatrix n g).ofConv (endNativeCompactType a false) v i =
      atPoint (lemma47NativePointOfMatrix n g).ofConv (endNativeCompactType a true) v i := by
  have hr (j : I) : (g⁻¹).val j i * g.val i i = (1 : M) j i := by
    have h := congrFun (congrFun g.inv_mul j) i
    change (∑ t, (g⁻¹).val j t * g.val t i) = _ at h
    rw [Finset.sum_eq_single i] at h
    · exact h
    · intro t _ ht; rw [hcol t ht,mul_zero]
    · simp
  have hinv (j : I) : (g⁻¹).val j i = ((1 : M) j i) * g.val i i := by
    calc
      _ = ((g⁻¹).val j i * g.val i i) * g.val i i := by rw [mul_assoc,hi,mul_one]
      _ = _ := by rw [hr]
  rw [endNativeCompactType_atPoint, endNativeCompactType_atPoint, lemma47NativePointOfMatrix_apply]
  simp only [Bool.false_eq_true,if_false,if_true,Pi.smul_apply]
  congr 1
  change (∑ j, (g⁻¹).val j i * v j) = ∑ j, g.val i j * v j
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · rw [hinv,Matrix.one_apply_eq,one_mul]
  · intro t _ ht; rw [hrow t ht, zero_mul]
  · simp
  · intro t _ ht; rw [hinv,Matrix.one_apply_ne ht,zero_mul,zero_mul]
  · simp

/-- Fixing the active axis, a residual compact matrix changes the
lower end evaluation only by the determinant character. -/
theorem endNativeCompactType_axis_scale (a : ℕ) (i : I)
    (g : Matrix.GeneralLinearGroup I ℂ)
    (hcol : ∀ j, g.val j i = (1 : M) j i) (v : V) :
    atPoint (lemma47NativePointOfMatrix n g).ofConv (endNativeCompactType a false) v i =
      g.val.det ^ a • v i := by
  have hc (j : I) : (g⁻¹).val j i = (1 : M) j i := by
    have h := congrFun (congrFun g.inv_mul j) i
    change (∑ t, (g⁻¹).val j t * g.val t i) = _ at h
    simpa [hcol, Matrix.one_apply] using h
  rw [endNativeCompactType_atPoint,lemma47NativePointOfMatrix_apply]
  change g.val.det ^ a • (∑ j, (g⁻¹).val j i * v j) = _
  simp [hc,Matrix.one_apply]

/-- On each end type the active reflection acts on the
kernel of the active evaluation by the determinant character. -/
theorem endNativeCompactType_reflection_axisKernel (a : ℕ) (raised : Bool) (i : I)
    (g : Matrix.GeneralLinearGroup I ℂ)
    (hg : g.val = Matrix.diagonal (fun j ↦ if j = i then (-1 : ℂ) else 1))
    (v : V) (hv : v i = 0) :
    atPoint (lemma47NativePointOfMatrix n g).ofConv (endNativeCompactType a raised) v =
      (-1 : ℂ) ^ a • v := by
  classical
  have hdet : g.val.det = -1 := by
    rw [hg,Matrix.det_diagonal,Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hgg : g * g = 1 := by
    apply Units.ext
    change g.val * g.val = 1
    rw [hg,Matrix.diagonal_mul_diagonal]
    ext s t
    by_cases h : s = t
    · subst t; by_cases hs : s = i <;> simp [hs]
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  have hgi : g⁻¹ = g := inv_eq_of_mul_eq_one_right hgg
  have hvec : g.val *ᵥ v = v := by
    ext j
    rw [hg,Matrix.mulVec_diagonal]
    by_cases hj : j = i
    · subst j; simp [hv]
    · simp [hj]
  have htg : g.val.transpose = g.val := by rw [hg, Matrix.diagonal_transpose]
  rw [endNativeCompactType_atPoint, lemma47NativePointOfMatrix_apply, hdet, hgi, htg, hvec]
  cases raised <;> rfl

theorem endNativeCompactType_action (a : ℕ) (raised : Bool) (X : M) (v : V) :
    originalCompactMatrixAction n (endNativeCompactType a raised) X v =
      (a * X.trace) • v + (if raised then X *ᵥ v else -(X.transpose *ᵥ v)) := by
  let D := originalCompactTangentEquiv n ((originalNativeCompactLieEquiv n).symm X)
  let d := finiteDual base (compactCoordinateAlgebraicPointsSeparate n)
  have ht (z : V) : (letI := base; lieAction V D z) = X *ᵥ z := by
    change originalCompactMatrixAction n base X z = _
    rw [centralNativeCompactDefining_matrixAction]
    rfl
  have hd :
      (letI := transport d C; lieAction V D v) = -(X.transpose *ᵥ v) := by
    letI := d
    letI := transport d C
    apply (C).injective
    have h := (differential_natural D (transportHom d C) v).symm
    change C (lieAction V D v) = lieAction (Module.Dual ℂ V) D (C v) at h
    refine h.trans ?_
    apply LinearMap.ext
    intro z
    change (lieAction (Module.Dual ℂ V) D (C v)) z = (C (-(X.transpose *ᵥ v))) z
    rw [show (lieAction (Module.Dual ℂ V) D (C v)) z =
      -(C v) ((letI := base; lieAction V D z)) from finiteDual_differential base _ D (C v) z, ht]
    simp only [map_neg, LinearMap.neg_apply, coordinateCovectorEquiv_apply, coordinateCovector_apply]
    rw [dotProduct_comm (X.transpose *ᵥ v) z, Matrix.dotProduct_transpose_mulVec]
  have hχ : tangentFunctional B D (((χ ^ a : GroupLike ℂ B) : B)) = a * X.trace := by
    rw [GroupLike.val_pow, tangentFunctional_groupLike_pow χ, nativeDeterminant_tangent]
    simp [D]
  cases raised
  · letI := transport d C
    change LinearMap.tensorComponent (tangentFunctional B D)
      ((twist («V» := V) (χ ^ a)).coact v) =
        (a * X.trace) • v + -(X.transpose *ᵥ v)
    rw [differential_twist, hχ]
    exact (congrArg (fun z : V ↦ z + (a * X.trace) • v) hd).trans (add_comm _ _)
  · letI := base
    change LinearMap.tensorComponent (tangentFunctional B D)
      ((twist («V» := V) (χ ^ a)).coact v) = (a * X.trace) • v + X *ᵥ v
    rw [differential_twist, hχ]
    exact (congrArg (fun z : V ↦ z + (a * X.trace) • v) (ht v)).trans (add_comm _ _)

theorem endNativeCompactType_simple (a : ℕ) (raised : Bool) :
    letI := endNativeCompactType (m := m) a raised
    Nontrivial V ∧ ∀ U : TauCeti.Subcomodule ℂ B V, U = ⊥ ∨ U = ⊤ := by
  classical
  let d := endNativeCompactType (m := m) a raised
  letI := d
  refine ⟨inferInstance,fun U ↦ ?_⟩
  by_cases hb : U = ⊥
  · exact .inl hb
  right
  have hU : U.toSubmodule ≠ ⊥ := fun h ↦ hb (TauCeti.Subcomodule.toSubmodule_eq_bot.mp h)
  obtain ⟨v,hv,hv₀⟩ := (Submodule.ne_bot_iff U.toSubmodule).mp hU
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hz
    exact hv₀ (funext hz)
  have hstable (X : M) : (if raised then X *ᵥ v else -(X.transpose *ᵥ v)) ∈ U.toSubmodule := by
    let D := originalCompactTangentEquiv n ((originalNativeCompactLieEquiv n).symm X)
    have h := U.rid_lTensor_coact_mem (tangentFunctional B D) hv
    change originalCompactMatrixAction n d X v ∈ U.toSubmodule at h
    rw [endNativeCompactType_action a raised] at h
    exact (U.toSubmodule.add_mem_iff_right (U.toSubmodule.smul_mem _ hv)).mp h
  have hunit (j : I) : Pi.single j (1 : ℂ) ∈ U.toSubmodule := by
    have hmat (j i : I) :
        Matrix.single j i (1 : ℂ) *ᵥ v = v i • Pi.single j (1 : ℂ) := by
      ext t
      by_cases ht : t = j
      · subst t; simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
      · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, ht, Ne.symm ht]
    cases raised
    · have h := hstable (Matrix.single i j 1)
      simp only [Bool.false_eq_true, if_false, Matrix.transpose_single, hmat] at h
      simpa only [neg_neg, smul_smul, inv_mul_cancel₀ hi, one_smul] using
        U.toSubmodule.smul_mem (v i)⁻¹ (U.toSubmodule.neg_mem h)
    · have h := hstable (Matrix.single j i 1)
      simp only [if_true, hmat] at h
      simpa only [smul_smul, inv_mul_cancel₀ hi, one_smul] using U.toSubmodule.smul_mem (v i)⁻¹ h
  apply TauCeti.Subcomodule.toSubmodule_eq_top.mp
  apply top_unique
  intro v _
  rw [← (Pi.basisFun ℂ I).sum_repr v]
  exact U.toSubmodule.sum_mem fun i _ ↦
    U.toSubmodule.smul_mem _ (by simpa [Pi.basisFun_apply] using hunit i)

/-- The two possible end rows determine the rational compact factor. -/
theorem endNativeCompactType_equiv_of_highest
    (a : ℕ) (raised : Bool) (δ : CompactType A) (v : Fin δ.dim → ℂ) (hv : v ≠ 0)
    (hD : ∀ H : matrixDiagonalLie n, originalCompactMatrixAction n δ.action H.val v =
      matrixRowWeight n (fun i ↦ (a : ℂ) +
        (if raised then (if i = 0 then 1 else 0) else (if i = Fin.last m then -1 else 0))) H • v)
    (hE : ∀ i j : I, i < j →
      originalCompactMatrixAction n δ.action (Matrix.single i j 1) v = 0) :
    Nonempty ((pointRepresentation δ.action).Equiv (pointRepresentation (endNativeCompactType a raised))) := by
  let i : I := if raised then 0 else Fin.last m
  let v₀ : V := Pi.single i 1
  let μ : I → ℂ := fun j ↦ (a : ℂ) +
    (if raised then (if j = 0 then 1 else 0) else (if j = Fin.last m then -1 else 0))
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have he := congrFun h i
    simp [v₀] at he
  have hD₀ (H : matrixDiagonalLie n) :
      originalCompactMatrixAction n (endNativeCompactType a raised) H.val v₀ =
        matrixRowWeight n μ H • v₀ := by
    have hmat : H.val *ᵥ v₀ = H.val i i • v₀ := by
      ext j
      rw [← H.property.diagonal_diag]
      simp only [Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst j; rfl
      · simp [v₀, Pi.single_apply, hj]
    have htrans : H.val.transpose = H.val := by
      rw [← H.property.diagonal_diag, Matrix.diagonal_transpose]
    have hsum : matrixRowWeight n μ H =
        (a : ℂ) * H.val.trace + if raised then H.val i i else -H.val i i := by
      change (∑ j, μ j * H.val j j) = _
      simp only [μ, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.trace]
      cases raised <;> simp [i, apply_ite]
    rw [endNativeCompactType_action, hsum, add_smul, htrans, hmat]
    cases raised <;> simp
  have hE₀ (p q : I) (hpq : p < q) :
      originalCompactMatrixAction n (endNativeCompactType a raised) (Matrix.single p q 1) v₀ = 0 := by
    have ht : (Matrix.single p q (1 : ℂ)).trace = 0 := by
      simp [Matrix.trace, Matrix.single_apply, hpq.ne]
    rw [endNativeCompactType_action, ht, mul_zero, zero_smul, zero_add]
    cases raised
    · have hp : p ≠ Fin.last m := fun h ↦ (not_lt_of_ge (Fin.le_last q)) (h ▸ hpq)
      ext j
      simp [v₀, i, Matrix.transpose_single, Matrix.mulVec, dotProduct, Matrix.single_apply,
        Pi.single_apply, hp]
    · have hq : q ≠ 0 := fun h ↦ (not_lt_of_ge (Fin.zero_le p)) (h ▸ hpq)
      ext j
      simp [v₀, i, Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, hq]
  obtain ⟨F,_⟩ := exists_nativeCompactEquiv_of_matrixHighest δ.action (endNativeCompactType a raised)
    δ.simple (endNativeCompactType_simple a raised) μ v v₀ hv hv₀ hD hD₀ hE hE₀
  exact ⟨F⟩

/-- The highest row of the actual active end block identifies its
factor in the full compact constituent, retaining the unchanged
representation of the other blocks. -/
theorem endNativeTensor_of_highest
    {r : ℕ} {J «V» : Type} [Fintype J] [DecidableEq J]
    [AddCommGroup «V»] [Module ℂ «V»] [FiniteDimensional ℂ «V»]
    (label : Fin r → J) (j : J) (g : {i : Fin r // label i = j} ≃ I)
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra r) «V»)
    (U : Subrepresentation (matrixBlockPointRepresentation label c)) (hU : IsAtom U)
    (a : ℕ) (raised : Bool) (v : U.toSubmodule) (hv : (v : «V») ≠ 0) :
    let b := blockAxesOfEquiv label j g
    let ι (X : M) := Matrix.reindex b b
      (Matrix.fromBlocks X 0 0 (0 : Matrix {i : Fin r // label i ≠ j}
        {i : Fin r // label i ≠ j} ℂ))
    let μ : I → ℂ := fun i ↦ (a : ℂ) +
      (if raised then (if i = 0 then 1 else 0) else (if i = Fin.last m then -1 else 0))
    (∀ H : matrixDiagonalLie n, originalCompactMatrixAction r c (ι H.val) v =
      matrixRowWeight n μ H • (v : «V»)) →
    (∀ i k : I, i < k → originalCompactMatrixAction r c (ι (Matrix.single i k 1)) v = 0) →
    let G := Matrix.GeneralLinearGroup {i : Fin r // label i = j} ℂ
    let K := ∀ k : {i : J // i ≠ j}, Matrix.GeneralLinearGroup {i : Fin r // label i = k.val} ℂ
    let e := (matrixBlockPoints_activeEquiv label j).toMonoidHom
    let q := (lemma47NativePointOfMatrixHom n).comp (Units.map (Matrix.reindexAlgEquiv ℂ ℂ g).toMonoidHom)
    ∃ σ : FDRep ℂ K,
      Nonempty ((Representation.tprod
        (((pointRepresentation (endNativeCompactType a raised)).comp q).comp
          ((MonoidHom.fst G K).comp e))
        (σ.ρ.comp ((MonoidHom.snd G K).comp e))).Equiv U.toRepresentation) := by
  intro b ι μ hD hE G K e q
  obtain ⟨δ,σ,_,⟨F⟩⟩ := matrixBlockAtom_rationalActiveTensor label j c U hU g
  let L := (matrixDiagonalLie n) ⊕ {p : I × I // p.1 < p.2}
  let X : L → M := Sum.elim Subtype.val (fun p ↦ Matrix.single p.val.1 p.val.2 1)
  let χ₀ : L → ℂ := Sum.elim (matrixRowWeight n μ) (fun _ ↦ 0)
  obtain ⟨u,hu,he⟩ := matrixBlock_activeTensor_has_commonEigenvector label j c U σ.ρ g δ F
    X χ₀ v hv (by
      intro l
      rcases l with H | p
      · exact hD H
      · simpa only [X, χ₀, Sum.elim_inr, zero_smul] using hE p.val.1 p.val.2 p.property)
  obtain ⟨E⟩ := endNativeCompactType_equiv_of_highest a raised δ u hu
    (fun H ↦ he (.inl H)) (fun i j hij ↦ by
      simpa only [X, χ₀, Sum.elim_inr, zero_smul] using he (.inr ⟨(i,j),hij⟩))
  let ρ₁ := ((pointRepresentation (endNativeCompactType a raised)).comp q).comp
    ((MonoidHom.fst G K).comp e)
  let ρ₂ := ((pointRepresentation δ.action).comp q).comp ((MonoidHom.fst G K).comp e)
  let ρσ := σ.ρ.comp ((MonoidHom.snd G K).comp e)
  let E₀ : (Representation.tprod ρ₁ ρσ).Equiv (Representation.tprod ρ₂ ρσ) :=
    Representation.Equiv.mk (TensorProduct.congr E.symm.toLinearEquiv (LinearEquiv.refl ℂ σ))
      (fun s ↦ by
        apply TensorProduct.ext'
        intro u w
        simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
          LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
        exact congrArg (fun v ↦ v ⊗ₜ[ℂ] σ.ρ (e s).2 w)
          (E.symm.toIntertwiningMap.isIntertwining _ _ (q (e s).1) u))
  exact ⟨σ,⟨E₀.trans F⟩⟩

end ClassicalFPP.SectionFour
