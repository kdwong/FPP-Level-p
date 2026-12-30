import ClassicalFPP.SectionFourLemma47CompactProductPoint
import ClassicalFPP.SectionFourTrivialWallCompactRestriction
import ClassicalFPP.SectionFourTrivialTensorFoldScalar

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "A" => compactSymplecticCoordinateAlgebra n

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (q : Fin b)

local notation "x" => lemma47SplitAxis I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x

/-- The original fine compact point acting by minus one on the
specified trivial line and by identity on every other factor. -/
def prescribedEndReflection : B →ₐ[ℂ] ℂ :=
  lemma47SplitCompactProductPoint e d hd he
    (1 : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)).ofConv
    (fun _ ↦ (1 : WithConv (RealPlane.planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)).ofConv)
    (fun p ↦ if p = .inr q then -1 else 1)
    (fun p ↦ by by_cases hp : p = .inr q <;> simp [hp])

theorem prescribedEndReflection_native :
    (lemma47SignedWallNativePoint x (toConv (prescribedEndReflection e d hd he q))).val =
      Matrix.diagonal (fun i : Fin n ↦ if i = e (.inr ⟨.inr (.inr q),0⟩) then -1 else 1) := by
  classical
  let a := prescribedEndReflection e d hd he q
  let q₀ := (1 : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)).ofConv
  let p₀ (_ : Fin R) :=
    (1 : WithConv (RealPlane.planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)).ofConv
  let L : J := .inr (.inr q)
  let z (i : Fin j ⊕ Fin b) : ℂ := if i = .inr q then -1 else 1
  have hz (i : Fin j ⊕ Fin b) : z i ^ 2 = 1 := by
    by_cases hi : i = .inr q <;> simp [z, hi]
  let D := lemma47CompactProductPointData q₀ p₀ z hz
  have hD : lemma47SplitCompactBlockPointsEquiv I e d hd he a = D :=
    lemma47SplitCompactProductPoint_data e d hd he q₀ p₀ z hz
  have h := lemma47SplitCompact_nativePhaseMatrix I e d hd he a
  rw [hD] at h
  have hres : D.val.1.val = 1 := by
    change (lemma47CompactProductPointData q₀ p₀ z hz).val.1.val = 1
    rw [lemma47CompactProductPointData_residual]
    apply Matrix.ext
    intro i j
    change (1 : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ))
      (compactComplexDefiningMatrix m i j) = _
    simpa only [AlgHom.convOne_apply, Algebra.algebraMap_self_apply, Matrix.one_apply]
      using compactComplexDefiningMatrix_counit m i j
  have hresPhase : D.val.1.val.toBlocks₁₁ + Complex.I • D.val.1.val.toBlocks₁₂ = 1 := by
    rw [hres]
    apply Matrix.ext
    intro i j
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.one_apply]
  have hplane (i : Fin R) : RealPlane.planeOrthogonalGenericMatrix.map (p₀ i) = 1 := by
    apply Matrix.ext
    intro u v
    change (1 : WithConv (RealPlane.planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ))
      (RealPlane.planeOrthogonalGenericMatrix u v) = _
    simpa only [AlgHom.convOne_apply, Algebra.algebraMap_self_apply, Matrix.one_apply]
      using RealPlane.planeOrthogonalGenericMatrix_counit u v
  let η (l : J) (_ : I l) : ℂ := if l = L then -1 else 1
  have hblock (l : J) : (D.val.2 l).val = Matrix.diagonal (η l) := by
    cases l with
    | inl i =>
      change ((lemma47CompactProductPointData q₀ p₀ z hz).val.2 (.inl i)).val = _
      rw [lemma47CompactProductPointData_plane, hplane i, mul_one,
        mul_eq_one_comm.mp RealPlane.planeIsotropicChange_inverse_mul]
      simp [η, L]
    | inr i =>
      change ((lemma47CompactProductPointData q₀ p₀ z hz).val.2 (.inr i)).val = _
      rw [lemma47CompactProductPointData_line]
      simp [η, L, z]
  apply (Matrix.reindexAlgEquiv ℂ ℂ e).symm.injective
  change ((originalNativeSymplecticMatrixCoordinates n).points
    (toConv (a.comp (lemma47SplitCompactComplexRestriction x).toAlgHom))).val.submatrix e e =
      (Matrix.diagonal (fun i : Fin n ↦ if i = e (.inr ⟨L,0⟩) then (-1 : ℂ) else 1)).submatrix e e
  rw [h, hresPhase, funext hblock, Matrix.blockDiagonal'_diagonal,
    ← Matrix.diagonal_one, Matrix.fromBlocks_diagonal]
  apply Matrix.ext
  intro u w
  simp only [Matrix.diagonal_apply, Matrix.submatrix_apply, e.injective.eq_iff]
  by_cases huw : u = w
  · subst w
    rcases u with i | ⟨l,i⟩
    · simp
    · by_cases hl : l = L
      · subst l
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simp [η]
      · have hi : (⟨l,i⟩ : Sigma I) ≠ ⟨L,0⟩ := fun heq ↦ hl (congrArg Sigma.fst heq)
        simp [η, hl, hi]
  · simp [huw]

/-- The active reflection acts on the complete inducing coefficient
by the prescribed parity of the original trivial line. -/
theorem prescribedEndReflection_coefficient (a : ℕ)
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) :
    let Z := lemma47SplitInducingCoefficient e d hd he a k hk H
    ∀ v : Z.V, atPoint (prescribedEndReflection e d hd he q) Z.coaction v =
      (-1 : ℂ) ^ (a - 1) • v := by
  let p := prescribedEndReflection e d hd he q
  let r := (1 : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)).ofConv
  let s := fun i : Fin R ↦ (1 : WithConv (RealPlane.planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)).ofConv
  let z := fun i : Fin j ⊕ Fin b ↦ if i = .inr q then (-1 : ℂ) else 1
  have hz (i : Fin j ⊕ Fin b) : z i ^ 2 = 1 := by by_cases hi : i = .inr q <;> simp [z,hi]
  have hp : p = lemma47SplitCompactProductPoint e d hd he r s z hz := rfl
  let Hr := lemma47SplitResidualModule I e d hd he (Equiv.refl (Fin m)) H
  let S (i : Fin b) := lemma47SplitInducingLine e d hd he a (.inr i)
  let T (i : Fin j) := lemma47SplitInducingLine e d hd he a (.inl i)
  let U (i : Fin R) := lemma47SplitInducingPlane e d hd he k hk i
  have hH (v : Hr.V) : atPoint p Hr.coaction v = (1 : ℂ) • v := by
    rw [lemma47SplitResidualModule_atPoint, hp, lemma47SplitCompactProductPoint_residual,
      atPoint_convOne,one_smul]
  have hS (i : Fin b) (v : (S i).V) : atPoint p (S i).coaction v = z (.inr i) ^ (a - 1) • v := by
    rw [lemma47SplitLineParity_atPoint, hp]
    change (((lemma47SplitCompactBlockPointsEquiv I e d hd he _).val.2 (.inr (.inr i))).val 0 0) ^
      (a - 1) • v = _
    rw [lemma47SplitCompactProductPoint_line]
  have hT (i : Fin j) (v : (T i).V) : atPoint p (T i).coaction v = (1 : ℂ) • v := by
    rw [lemma47SplitLineParity_atPoint, hp]
    change (((lemma47SplitCompactBlockPointsEquiv I e d hd he _).val.2 (.inr (.inl i))).val 0 0) ^
      a • v = _
    rw [lemma47SplitCompactProductPoint_line]
    simp [z]
  have hU (i : Fin R) (v : (U i).V) : atPoint p (U i).coaction v = (1 : ℂ) • v := by
    rw [lemma47SplitDiscretePlaneModule_atPoint, hp, lemma47SplitCompactProductPoint_plane,
      atPoint_convOne, one_smul]
  have hS₀ := tensorFold_scalar p (List.ofFn (fun i : Fin b ↦ i)) S Hr
    (fun i ↦ z (.inr i) ^ (a - 1)) 1 (List.ofFn S) (by rw [List.map_ofFn] <;> rfl)
    (fun i _ ↦ hS i) hH
  have hprod : ((List.ofFn (fun i : Fin b ↦ i)).map (fun i ↦ z (.inr i) ^ (a - 1))).prod =
      (-1 : ℂ) ^ (a - 1) := by
    rw [List.map_ofFn, List.prod_ofFn, Finset.prod_eq_single q]
    · simp [z]
    · intro i _ hi; simp [z,hi]
    · simp
  rw [hprod,mul_one] at hS₀
  have hT₀ := tensorFold_scalar p (List.ofFn (fun i : Fin j ↦ i)) T _
    (fun _ ↦ 1) ((-1 : ℂ) ^ (a - 1)) (List.ofFn T) (by rw [List.map_ofFn] <;> rfl)
    (fun i _ ↦ hT i) hS₀
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, Finset.prod_const_one,one_mul] at hT₀
  have hU₀ := tensorFold_scalar p (List.ofFn (fun i : Fin R ↦ i)) U _
    (fun _ ↦ 1) ((-1 : ℂ) ^ (a - 1)) (List.ofFn U) (by rw [List.map_ofFn] <;> rfl)
    (fun i _ ↦ hU i) hT₀
  simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, Finset.prod_const_one, one_mul,
    lemma47SplitInducingCoefficient] using hU₀

end ClassicalFPP.SectionFour
