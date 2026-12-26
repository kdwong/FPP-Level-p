import ClassicalFPP.SpinCovariance
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPlaneSubgroups

noncomputable section

open CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]

private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- The oriented defining rotation $v\mapsto v_j e_i-v_i e_j$. -/
def vectorRotation (i j : I) : Module.End ℝ (I → ℝ) :=
  (LinearMap.proj j).smulRight (Pi.basisFun ℝ I i) -
    (LinearMap.proj i).smulRight (Pi.basisFun ℝ I j)

/-- The half-angle formula fixes the orientation and normalization of a spin plane subgroup. -/
def PlaneFormula (i j : I) (r : Multiplicative ℝ →* compactSpin I) : Prop :=
  ∀ t : ℝ, (r (Multiplicative.ofAdd t) : CliffordAlgebra (realForm I)) =
    Real.cos (t / 2) • (1 : CliffordAlgebra (realForm I)) -
      Real.sin (t / 2) • (CliffordAlgebra.ι (realForm I) (Pi.basisFun ℝ I i) *
        CliffordAlgebra.ι (realForm I) (Pi.basisFun ℝ I j))

/-- Each oriented coordinate plane has an actual continuous spin subgroup in this normalization. -/
theorem exists_coordinatePlane [TopologicalSpace (CliffordAlgebra (realForm I))]
    [IsModuleTopology ℝ (CliffordAlgebra (realForm I))] {i j : I} (hij : i ≠ j) :
    ∃ r : Multiplicative ℝ →* compactSpin I,
      Continuous (fun t : ℝ ↦ r (Multiplicative.ofAdd t)) ∧ PlaneFormula i j r ∧
      ∀ v : I → ℝ, HasDerivAt (fun t : ℝ ↦
        (spinVectorAction (realForm I) (r (Multiplicative.ofAdd t)) : Module.End ℝ (I → ℝ)) v)
        (vectorRotation i j v) 0 := by
  obtain ⟨r, hc, hr⟩ := exists_spinCircularSubgroup (realForm I)
    (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)
    (by rw [typeDCliffordCoordinate_sq]; norm_num)
    (by simp only [typeDCliffordCoordinate_sq]) (typeDCliffordCoordinate_ortho (-1) i j hij)
  let s : Multiplicative ℝ →* compactSpin I :=
    { toFun t := r (Multiplicative.ofAdd (-t.toAdd / 2))
      map_one' := by simp
      map_mul' t u := by
        change r (Multiplicative.ofAdd (-(t.toAdd + u.toAdd) / 2)) = _
        rw [neg_add, add_div]
        exact map_mul r (Multiplicative.ofAdd (-t.toAdd / 2)) (Multiplicative.ofAdd (-u.toAdd / 2)) }
  refine ⟨s, hc.comp (continuous_neg.div_const 2), ?_, ?_⟩
  · intro t
    change (r (Multiplicative.ofAdd (-t / 2)) : CliffordAlgebra (realForm I)) = _
    rw [hr, typeDCliffordCoordinate_sq, inv_neg, inv_one, neg_one_smul,
      CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (typeDCliffordCoordinate_ortho (-1) j i hij.symm), neg_neg]
    simp only [neg_div, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]
  · intro v
    have h := hasDerivAt_spinPlaneAction (realForm I) (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)
      r Real.cos Real.sin Real.cos_zero Real.sin_zero (by simpa using Real.hasDerivAt_cos 0)
      (by simpa using Real.hasDerivAt_sin 0) Real.cos_neg Real.sin_neg hr v
    have ht : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.div_const 2
    have hd := h.scomp_of_eq (x := (0 : ℝ)) ht (by norm_num)
    have hD : spinPlaneInfinitesimal (realForm I) (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j) v =
        (-2 : ℝ) • vectorRotation i j v := by
      rw [show spinPlaneInfinitesimal (realForm I) (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j) =
        (2 : ℝ) • (orthogonalDiagonalGenerator (fun _ : I ↦ (-1 : ℝ)) i j).mulVecLin from by
          simpa only [Pi.basisFun_apply] using
            spinPlaneInfinitesimal_weightedSumSquares (fun _ : I ↦ (-1 : ℝ)) i j (by norm_num)]
      simp only [LinearMap.smul_apply, orthogonalDiagonalGenerator, Matrix.mulVecLin_apply,
        Matrix.sub_mulVec, Matrix.single_mulVec_eq, one_mul,
        neg_div_neg_eq, div_self (by norm_num : (1 : ℝ) ≠ 0), one_smul,
        vectorRotation, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Pi.basisFun_apply]
      module
    rw [hD] at hd
    simp only [smul_smul, show (-1 / 2 : ℝ) * (-2) = 1 by norm_num, one_smul] at hd
    convert hd using 1 <;> rfl

/-- The oriented plane subgroup in the canonical module topology on the real Clifford algebra. -/
def coordinatePlane {i j : I} (hij : i ≠ j) : Multiplicative ℝ →* compactSpin I := by
  letI : TopologicalSpace (CliffordAlgebra (realForm I)) := moduleTopology ℝ _
  exact (exists_coordinatePlane hij).choose

theorem coordinatePlane_formula {i j : I} (hij : i ≠ j) : PlaneFormula i j (coordinatePlane hij) := by
  let : TopologicalSpace (CliffordAlgebra (realForm I)) := moduleTopology ℝ _
  exact (exists_coordinatePlane hij).choose_spec.2.1

theorem coordinatePlane_continuous {i j : I} (hij : i ≠ j) :
    letI : TopologicalSpace (CliffordAlgebra (realForm I)) := moduleTopology ℝ _
    Continuous (fun t : ℝ ↦ coordinatePlane hij (Multiplicative.ofAdd t)) := by
  let : TopologicalSpace (CliffordAlgebra (realForm I)) := moduleTopology ℝ _
  exact (exists_coordinatePlane hij).choose_spec.1

theorem coordinatePlane_vector_hasDerivAt {i j : I} (hij : i ≠ j) (v : I → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (spinVectorAction (realForm I)
      (coordinatePlane hij (Multiplicative.ofAdd t)) : Module.End ℝ (I → ℝ)) v)
      (vectorRotation i j v) 0 := by
  let : TopologicalSpace (CliffordAlgebra (realForm I)) := moduleTopology ℝ _
  exact (exists_coordinatePlane hij).choose_spec.2.2 v

private theorem complexify_coordinate (i : I) :
    complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ))
      (CliffordAlgebra.ι (realForm I) (Pi.basisFun ℝ I i)) =
        CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I i) := by
  rw [complexifyCoordinateClifford_ι]
  congr 1
  funext j
  change ((Pi.basisFun ℝ I i j : ℝ) : ℂ) = Pi.basisFun ℂ I i j
  by_cases h : j = i <;> simp [Pi.basisFun_apply, h]

/-- The actual represented plane subgroup has the prescribed Clifford half-angle action. -/
theorem fullRepresentation_plane {X : Type*} [AddCommGroup X] [Module ℂ X]
    (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
    {i j : I} {r : Multiplicative ℝ →* compactSpin I} (hr : PlaneFormula i j r) (t : ℝ) :
    fullRepresentation F (r (Multiplicative.ofAdd t)) =
      (Real.cos (t / 2) : ℂ) • (1 : Module.End ℂ X) -
        (Real.sin (t / 2) : ℂ) • (coordinate F i * coordinate F j) := by
  have h := congrArg (complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ))) (hr t)
  rw [map_sub, map_smul, map_smul, map_one, map_mul, complexify_coordinate, complexify_coordinate] at h
  have hs (a : ℝ) (z : CliffordAlgebra (form I)) : a • z = (a : ℂ) • z :=
    (algebraMap_smul ℂ a z).symm
  simp_rw [hs] at h
  change F (complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ)) (r (Multiplicative.ofAdd t)).val) = _
  rw [h, map_sub, map_smul, map_smul, map_one, map_mul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the actual oriented plane action gives $-c(e_i)c(e_j)/2$. -/
theorem fullRepresentation_plane_hasDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
    {i j : I} {r : Multiplicative ℝ →* compactSpin I} (hr : PlaneFormula i j r) (x : X) :
    HasDerivAt (fun t : ℝ ↦ fullRepresentation F (r (Multiplicative.ofAdd t)) x)
      (rotation F i j x) 0 := by
  have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).cos
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).sin
  have he : (fun t : ℝ ↦ fullRepresentation F (r (Multiplicative.ofAdd t)) x) =
      fun t : ℝ ↦ Real.cos (t / 2) • x - Real.sin (t / 2) • (coordinate F i * coordinate F j) x := by
    funext t
    rw [fullRepresentation_plane F hr]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [← algebraMap_smul ℂ (Real.cos (t / 2)) x,
      ← algebraMap_smul ℂ (Real.sin (t / 2)) ((coordinate F i * coordinate F j) x)]
    rfl
  have hd : rotation F i j x = -((1 / 2 : ℝ) • (coordinate F i * coordinate F j) x) := by
    rw [rotation, LinearMap.smul_apply, neg_smul,
      ← algebraMap_smul ℂ (1 / 2 : ℝ) ((coordinate F i * coordinate F j) x)]
    norm_num
  rw [he, hd]
  convert (hc.smul_const x).sub (hs.smul_const ((coordinate F i * coordinate F j) x)) using 1 <;>
    first | rfl | simp only [zero_smul, zero_sub]

/-- The same actual plane subgroup differentiates on each half-spin space with the prescribed sign. -/
theorem halfRepresentation_plane_hasDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
    (he : Even (Fintype.card I)) (ε : ℂ)
    {i j : I} {r : Multiplicative ℝ →* compactSpin I} (hr : PlaneFormula i j r)
    (x : chirality F.toAlgHom ε) :
    HasDerivAt (fun t : ℝ ↦ (halfRepresentation F ε (r (Multiplicative.ofAdd t)) x).val)
      (halfRotation F.toAlgHom he ε i j x).val 0 :=
  fullRepresentation_plane_hasDerivAt F.toAlgHom hr x.val

end ClassicalFPP.SpinClifford
