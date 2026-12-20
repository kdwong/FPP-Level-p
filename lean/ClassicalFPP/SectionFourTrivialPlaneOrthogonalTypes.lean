import ClassicalFPP.SectionFourTrivialPlaneRationalConstituent
import ClassicalFPP.SectionFourTrivialPlaneTensorTransition
import ClassicalFPP.SectionFourTrivialPlanePointCovariance

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra LieModule Representation WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 3) ℝ) := isKilling_sp

local notation "G" => Matrix.GeneralLinearGroup (Fin 3) ℂ
local notation "A" => compactSymplecticCoordinateAlgebra 3
local notation "p" => lemma47NativePointOfMatrixHom 3

/-- The orthogonal subgroup of the group of invertible plane matrices. -/
def planeOrthogonalMatrixGroup : Subgroup G where
  carrier := {g | g.val.transpose * g.val = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change (g.val * h.val).transpose * (g.val * h.val) = 1
    rw [Matrix.transpose_mul]
    calc
      (h.val.transpose * g.val.transpose) * (g.val * h.val) =
          h.val.transpose * ((g.val.transpose * g.val) * h.val) := by noncomm_ring
      _ = 1 := by rw [hg, Matrix.one_mul, hh]
  inv_mem' {g} hg := by
    change g.val.transpose * g.val = 1 at hg
    have h : (g⁻¹).val = g.val.transpose := by
      calc
        (g⁻¹).val = (g.val.transpose * g.val) * (g⁻¹).val := by rw [hg, Matrix.one_mul]
        _ = g.val.transpose := by rw [Matrix.mul_assoc, g.mul_inv, Matrix.mul_one]
    change (g⁻¹).val.transpose * (g⁻¹).val = 1
    rw [h, Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hg

local notation "O" => planeOrthogonalMatrixGroup

/-- Restriction to an invariant subspace of a native rational compact
module at its orthogonal points. -/
def planeNativeOrthogonalType
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A V) (U : Submodule ℂ V)
    (hU : ∀ g : O, ∀ u ∈ U, atPoint (p g.val).ofConv c u ∈ U) :
    Representation ℂ O U := by
  let ρ := (pointRepresentation c).comp ((p).comp (O).subtype)
  exact
    { toFun := fun g ↦ (ρ g).restrict (hU g)
      map_one' := LinearMap.ext fun u ↦ Subtype.ext (DFunLike.congr_fun (map_one ρ) u.val)
      map_mul' := fun g h ↦ LinearMap.ext fun u ↦
        Subtype.ext (DFunLike.congr_fun (map_mul ρ g h) u.val) }

@[simp] theorem planeNativeOrthogonalType_apply
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A V) (U : Submodule ℂ V) (hU) (g : O) (u : U) :
    ((planeNativeOrthogonalType c U hU g u : U) : V) = atPoint (p g.val).ofConv c u := rfl

/-- A partial evaluation on an irreducible native orthogonal summand
detects a primitive vector of integral circle degree. -/
theorem planeNativeDegree_of_partialEvaluation
    {V D : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (c : RationalRepresentation A V)
    (k : ℕ) (hs : PlaneFibreSmallWeights (D := D) k)
    (F : V →ₗ[ℂ] D) (hF : F ≠ 0)
    (hH : ∀ u, F (originalCompactMatrixAction 3 c cartanH.val u) = 2 • ⁅planeH,F u⁆)
    (hbound : ∀ u : V, u ≠ 0 → ∀ z : ℂ,
      originalCompactMatrixAction 3 c cartanH.val u = (2 * z) • u →
      ∃ j : ℤ, z = (j : ℂ) ∧ |j| ≤ (k : ℤ) + 1)
    (eigenvalue : ℂ) (hSign : ∀ u, atPoint (p (-(1 : G))).ofConv c u = eigenvalue • u) :
    let lie := (originalCompactMatrixAction 3 c).comp compactLie.incl
    letI : LieRingModule compactLie V := LieRingModule.compLieHom V lie
    letI : LieModule ℂ compactLie V := LieModule.compLieHom V lie
    ∃ (U : LieSubmodule ℂ compactLie V) (l : ℕ) (u : U),
      IsAtom U ∧ compact_sl2.HasPrimitiveVectorWith u (2 * (l : ℂ)) ∧
      (l = k ∨ l = k + 1) ∧ F.comp U.toSubmodule.subtype ≠ 0 ∧
      ∀ g : O, ∀ z ∈ U, atPoint (p g.val).ofConv c z ∈ U := by
  intro lie
  letI : LieRingModule compactLie V := LieRingModule.compLieHom V lie
  letI : LieModule ℂ compactLie V := LieModule.compLieHom V lie
  obtain ⟨U,hU,⟨z,hz,hFz⟩,hpoint⟩ :=
    exists_planeNative_contributing_irreducible c F hF eigenvalue hSign
  have hFU : F.comp U.toSubmodule.subtype ≠ 0 := fun h ↦ hFz (DFunLike.congr_fun h (⟨z, hz⟩ : U))
  letI : LieModule.IsIrreducible ℂ compactLie U :=
    (TauCeti.isIrreducible_iff_isAtom U).2 hU
  have hz₀ : z ≠ 0 := fun h ↦ hFz (by rw [h, map_zero])
  letI : Nontrivial U :=
    nontrivial_of_ne ⟨z,hz⟩ 0 (fun h ↦ hz₀ (congrArg Subtype.val h))
  obtain ⟨v,N,P⟩ := TauCeti.exists_hasPrimitiveVectorWith (K := ℂ) U compact_sl2
  have hv : (v : V) ≠ 0 := fun h ↦ P.ne_zero (Subtype.ext h)
  have hN : originalCompactMatrixAction 3 c cartanH.val v = (2 * ((N : ℂ) / 2)) • (v : V) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    exact congrArg Subtype.val P.lie_h
  obtain ⟨a,ha,hbd⟩ := hbound v hv _ hN
  have hnonneg : 0 ≤ a := by
    have h := congrArg Complex.re ha
    change ((N : ℂ) / ((2 : ℕ) : ℂ)).re = (a : ℂ).re at h
    simp only [Complex.div_natCast_re, Complex.natCast_re, Complex.intCast_re] at h
    exact_mod_cast (show 0 ≤ (a : ℝ) by rw [← h]; positivity)
  let l := a.toNat
  have hl : (l : ℤ) = a := Int.toNat_of_nonneg hnonneg
  have hnl : (N : ℂ) = 2 * (l : ℂ) := by
    have ha' : (a : ℂ) = (l : ℂ) := by exact_mod_cast hl.symm
    rw [ha'] at ha
    linear_combination 2 * ha
  have Pl : compact_sl2.HasPrimitiveVectorWith v (2 * (l : ℂ)) := hnl ▸ P
  have hkl : l ≤ k + 1 := by
    rw [abs_of_nonneg hnonneg,← hl] at hbd
    exact_mod_cast hbd
  refine ⟨U,l,v,hU,Pl,?_,hFU,fun g ↦ hpoint g.val g.property⟩
  apply planeDegree_eq_of_contributing_evaluation k l hkl hs v Pl _ hFU
  intro u
  change F (originalCompactMatrixAction 3 c cartanH.val u) = (2 : ℂ) • ⁅planeH, F (u : V)⁆
  simpa only [two_nsmul, two_smul] using hH (u : V)

/-- The trace-free symmetric representation of the algebraic
orthogonal group. -/
def planeOrthogonalSymmetric : Representation ℂ O symmetricTracefree where
  toFun g := planeOrthogonalCongruence g.val.val g.property
  map_one' := LinearMap.ext fun v ↦ Subtype.ext (by simp [planeOrthogonalCongruence])
  map_mul' g h := LinearMap.ext fun v ↦ Subtype.ext (by
    change (g.val.val * h.val.val) * v.val * (g.val.val * h.val.val).transpose =
      g.val.val * (h.val.val * v.val * h.val.val.transpose) * g.val.val.transpose
    rw [Matrix.transpose_mul]
    noncomm_ring)

theorem planeIsotropicChange_mul_inverse :
    planeIsotropicChange * planeIsotropicChangeInverse = 1 :=
  mul_eq_one_comm.mp planeIsotropicChange_inverse_mul

/-- The native real-coordinate plane point in the first two coordinates
of the active three-dimensional block. -/
def planeNativeFineMatrix (g : WithConv (planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ))
    (s : ℂ) : Mat :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks
      (planeIsotropicChange * (planeOrthogonalGenericMatrix.map g.ofConv) * planeIsotropicChangeInverse)
      0 0 (Matrix.diagonal fun _ : Fin 1 ↦ s))

/-- Cartan eigenvectors transform by the corresponding character at
the actual plane circle, also for a native ambient rational module. -/
theorem planeNativeFineCircle_at_eigen
    {W : Type*} [AddCommGroup W] [Module ℂ W] (c : RationalRepresentation A W)
    (z : ℂˣ) (g : G)
    (hg : g.val = planeNativeFineMatrix (toConv (planeOrthogonalDiagonalPoint z)) 1)
    (j : ℤ) (w : W)
    (hw : originalCompactMatrixAction 3 c cartanH.val w = (2 * (j : ℂ)) • w) :
    atPoint (p g).ofConv c w = ((z ^ j : ℂˣ) : ℂ) • w := by
  let M (X : Matrix (Fin 2) (Fin 2) ℂ) : Mat :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks X 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))
  let Q : G :=
    ⟨M planeIsotropicChange, M planeIsotropicChangeInverse,
      by simp [M,Matrix.fromBlocks_multiply,planeIsotropicChange_mul_inverse],
      by simp [M,Matrix.fromBlocks_multiply,planeIsotropicChange_inverse_mul]⟩
  have h₀ : (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm 0 = Sum.inl 0 := by decide
  have h₁ : (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm 1 = Sum.inl 1 := by decide
  have h₂ : (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm 2 = Sum.inr 0 := by decide
  have h₂' (h : 2 < (3 : ℕ)) :
      (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm ⟨2, h⟩ = Sum.inr 0 := h₂
  let ρ : Representation ℂ (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) W := pointRepresentation c
  let u := ρ ((p Q)⁻¹) w
  have hH : Q.val * (Matrix.single 0 0 (1 : ℂ) - Matrix.single 1 1 1) * (Q⁻¹).val =
      (1 / 2 : ℂ) • cartanH.val := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      norm_num [Q,M,cartanH,compactRotation,rotation,planeIsotropicChange, planeIsotropicChangeInverse,
        Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.mul_apply,Fin.sum_univ_three,
        h₀,h₁,h₂,h₂',Complex.I_sq,Matrix.single_apply] <;>
      (try simp [Fin.sum_univ_three, h₀, h₁, h₂, h₂']) <;> ring
  have hu : originalCompactMatrixAction 3 c (Matrix.single 0 0 (1 : ℂ) -
      Matrix.single 1 1 1) u = (j : ℂ) • u := by
    apply (Representation.apply_bijective ρ (p Q)).injective
    let D₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 0 1 - Matrix.single 1 1 1
    change ρ (p Q) (originalCompactMatrixAction 3 c D₀ u) = ρ (p Q) ((j : ℂ) • u)
    have hQu : ρ (p Q) u = w := Representation.self_inv_apply ρ (p Q) w
    have hCov : originalCompactMatrixAction 3 c (Q.val * D₀ * (Q⁻¹).val) (ρ (p Q) u) =
        ρ (p Q) (originalCompactMatrixAction 3 c D₀ u) :=
      originalCompactMatrixAction_conjugate_atPoint 3 c Q D₀ u
    calc
      _ = originalCompactMatrixAction 3 c (Q.val * D₀ * (Q⁻¹).val) w :=
        hCov.symm.trans (congrArg (originalCompactMatrixAction 3 c (Q.val * D₀ * (Q⁻¹).val)) hQu)
      _ = (j : ℂ) • w := by
        change originalCompactMatrixAction 3 c
          (Q.val * (Matrix.single 0 0 1 - Matrix.single 1 1 1) * (Q⁻¹).val) w = _
        rw [hH, map_smul, LinearMap.smul_apply, hw, smul_smul]
        congr 1
        ring
      _ = _ := (congrArg ((j : ℂ) • ·) hQu.symm).trans ((ρ (p Q)).map_smul _ u).symm
  let q := toConv (lemma47NativeDiagonalPoint 3 (pairedAxisValues 0 1 z))
  have hq : p g = p Q * q * (p Q)⁻¹ := by
    apply lemma47NativePoint_injective 3
    let N := (originalNativeSymplecticMatrixCoordinates 3).points
    change N (p g) = N (p Q * q * (p Q)⁻¹)
    have hg' : N (p g) = g := lemma47NativePointOfMatrix_apply 3 g
    have hQ' : N (p Q) = Q := lemma47NativePointOfMatrix_apply 3 Q
    rw [hg', map_mul N, map_mul N, map_inv N, hQ']
    apply Units.ext
    change g.val = Q.val * (N q).val * (Q⁻¹).val
    have hq' : (N q).val = Matrix.diagonal (fun i ↦ ((pairedAxisValues 0 1 z i : ℂˣ) : ℂ)) :=
      (lemma47NativeCompactHopfEquiv_atPoint 3 q).symm.trans
        (lemma47NativeDiagonalPoint_matrix 3 (pairedAxisValues 0 1 z))
    have hD : M (planeOrthogonalDiagonalMatrix z) = (N q).val := by
      rw [hq']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, h₀, h₁, h₂,
          planeOrthogonalDiagonalMatrix, pairedAxisValues, Matrix.diagonal_apply]
    have hMul (X Y : Matrix (Fin 2) (Fin 2) ℂ) : M (X * Y) = M X * M Y := by
      let reindex := Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3)
      change reindex (Matrix.fromBlocks (X * Y) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        reindex (Matrix.fromBlocks X 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
          reindex (Matrix.fromBlocks Y 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))
      rw [← map_mul]
      simp [Matrix.fromBlocks_multiply]
    rw [hg]
    change M (planeIsotropicChange *
      planeOrthogonalGenericMatrix.map (planeOrthogonalDiagonalPoint z) * planeIsotropicChangeInverse) =
      M planeIsotropicChange * (N q).val * M planeIsotropicChangeInverse
    rw [planeOrthogonalDiagonalPoint_matrix, hMul, hMul, hD]
  change pointRepresentation c (p g) w = _
  rw [hq,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply]
  change pointRepresentation c (p Q) (atPoint q.ofConv c u) = _
  rw [nativePairedCircle_at_eigen 0 1 c (by decide) z u j hu,map_smul,self_inv_apply]

/-- A sign in the last coordinate equals the central involution times
the plane half turn. -/
theorem planeNativeFineMatrix_lineSign_minus :
    planeNativeFineMatrix (1 : WithConv (planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)) (-1) =
      -planeNativeFineMatrix (toConv (planeOrthogonalDiagonalPoint (-1))) 1 := by
  have hOne : planeOrthogonalGenericMatrix.map
      (1 : WithConv (planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)).ofConv = 1 := by
    ext i j
    change Coalgebra.counit (R := ℂ) (planeOrthogonalGenericMatrix i j) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    exact (planeOrthogonalGenericMatrix_counit i j).trans Matrix.one_apply.symm
  have hNeg : planeOrthogonalGenericMatrix.map
      (toConv (planeOrthogonalDiagonalPoint (-1))).ofConv = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change planeOrthogonalGenericMatrix.map (planeOrthogonalDiagonalPoint (-1)) = _
    rw [planeOrthogonalDiagonalPoint_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [planeOrthogonalDiagonalMatrix]
  simp only [planeNativeFineMatrix, hOne, hNeg, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    planeIsotropicChange_mul_inverse]
  ext i j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).surjective j
  cases i <;> cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.one_apply] <;>
    split_ifs <;> norm_num

end ClassicalFPP.SectionFour.RealPlane
