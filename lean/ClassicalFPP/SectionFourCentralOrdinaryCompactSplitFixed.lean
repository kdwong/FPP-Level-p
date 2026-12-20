import ClassicalFPP.SectionFourCentralOrdinaryCompactPair
import ClassicalFPP.SectionFourCentralRegularSplitConjugate
import ClassicalFPP.SectionFourCentralCartanDecomposition

/-! The full rational compact stabilizer fixes every real split direction. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "B" => ℂ ⊗[ℝ] O
local notation "Idx" => Fin n ⊕ Fin n

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- The generic matrix of the full rational compact stabilizer commutes
with every actual real split direction, over its entire coordinate algebra. -/
theorem centralOriginalOrdinaryGenericMatrix_commute_all_split
    (d : centralSplitFunctions s hs) :
    Commute (centralOriginalOrdinaryGenericMatrix s hs)
      ((centralRealSplitLinear s hs d).val.map (algebraMap ℝ O)) := by
  let C : Matrix Idx Idx O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix Idx Idx O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  have hleft : C * Cinv = 1 := by
    change (centralRealCartanChange s hs).val.map (algebraMap ℝ O) *
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O) = 1
    rw [← Matrix.map_mul]
    have he := congrArg (fun X : Matrix.symplecticGroup (Fin n) ℝ ↦
      X.val.map (algebraMap ℝ O))
        (mul_inv_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ O) (map_zero _) (map_one _)] using he
  have hright : Cinv * C = 1 := by
    change ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O) *
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O) = 1
    rw [← Matrix.map_mul]
    have he := congrArg (fun X : Matrix.symplecticGroup (Fin n) ℝ ↦
      X.val.map (algebraMap ℝ O))
        (inv_mul_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ O) (map_zero _) (map_one _)] using he
  have hframe (e : centralSplitFunctions s hs) :
      C * Matrix.diagonal
        (fun i ↦ algebraMap ℝ O (Sum.elim e.val (fun k ↦ -e.val k) i)) * Cinv =
      (centralRealSplitLinear s hs e).val.map (algebraMap ℝ O) := by
    have he := congrArg (fun M : Matrix Idx Idx ℝ ↦ M.map (algebraMap ℝ O))
      (centralRealCartanChange_split s hs e.val e.property)
    rw [Matrix.map_mul, Matrix.map_mul] at he
    change C * (RealMixedCartan.splitDiagonal (Matrix.diagonal e.val)).map
        (algebraMap ℝ O) * Cinv =
      (centralRealSplitLinear s hs e).val.map (algebraMap ℝ O) at he
    have hdiag : Matrix.diagonal
        (fun i ↦ algebraMap ℝ O (Sum.elim e.val (fun k ↦ -e.val k) i)) =
        (RealMixedCartan.splitDiagonal (Matrix.diagonal e.val)).map
          (algebraMap ℝ O) := by
      ext i k
      rcases i with i | i <;> rcases k with k | k <;>
        (by_cases hik : i = k <;>
          simp [RealMixedCartan.splitDiagonal, Matrix.fromBlocks,
            hik])
    rw [hdiag]
    exact he
  have hr : Commute (centralOriginalOrdinaryGenericMatrix s hs)
      (C * Matrix.diagonal
        (fun i ↦ algebraMap ℝ O (centralRegularSplitWeights s hs i)) * Cinv) := by
    have he := hframe (centralRegularSplitFunction s hs)
    change _ = (centralRegularRealSplit s hs).val.map (algebraMap ℝ O) at he
    have he' : C * Matrix.diagonal
        (fun i ↦ algebraMap ℝ O (centralRegularSplitWeights s hs i)) * Cinv =
        (centralRegularRealSplit s hs).val.map (algebraMap ℝ O) := by
      simpa only [centralRegularSplitWeights, centralRegularSplitFunction] using he
    rw [he']
    exact centralOriginalOrdinaryGenericMatrix_commute_split s hs
  have hd := central_split_centralizer_conjugate_baseChange s hs C Cinv
    (centralOriginalOrdinaryGenericMatrix s hs) hleft hright hr d
  rw [hframe] at hd
  exact hd

/-- The generic complex compact matrix commutes with each complexified
real split direction. -/
theorem centralOriginalOrdinaryComplexGenericMatrix_commute_all_split
    (d : centralSplitFunctions s hs) :
    Commute (centralOriginalOrdinaryComplexGenericMatrix s hs)
      ((centralRealSplitLinear s hs d).val.map (algebraMap ℝ B)) := by
  let f : O →ₐ[ℝ] B := Algebra.TensorProduct.includeRight
  have h := congrArg (fun M : Matrix Idx Idx O ↦ M.map f)
    (centralOriginalOrdinaryGenericMatrix_commute_all_split s hs d).eq
  have hf : ((centralRealSplitLinear s hs d).val.map (algebraMap ℝ O)).map f =
      (centralRealSplitLinear s hs d).val.map (algebraMap ℝ B) := by
    ext i k
    exact f.commutes _
  rw [Matrix.map_mul, Matrix.map_mul, hf] at h
  exact h

/-- The restricted rational adjoint coaction fixes every actual real
split direction, including on disconnected compact components. -/
theorem centralOriginalOrdinaryAdjoint_fixes_all_split
    (d : centralSplitFunctions s hs) :
    (centralOriginalOrdinaryAmbientPair s hs).adjoint.coact
        ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) =
      ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) ⊗ₜ[ℂ] (1 : B) := by
  change TensorProduct.map LinearMap.id
      (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom.toLinearMap
      ((compactOriginalAdjoint n).coact
        ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)) = _
  apply (originalAdjoint_specialize_fixed_iff n
    (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom
    ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).mpr
  rw [← centralOriginalOrdinaryComplexGenericMatrix_restriction]
  have he :
      (symplecticComplexification
          ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val.map
          (algebraMap ℂ B) =
        (centralRealSplitLinear s hs d).val.map (algebraMap ℝ B) := by
    rw [symplecticComplexification_tmul, one_smul]
    ext i k
    exact IsScalarTower.algebraMap_apply ℝ ℂ B _
  rw [he]
  exact centralOriginalOrdinaryComplexGenericMatrix_commute_all_split s hs d

/-- The full compact adjoint coaction is trivial on the complex span of
the actual real split directions. -/
theorem centralOriginalOrdinaryAdjoint_fixes_splitSpan
    (H : centralComplexSplitSpan s hs) :
    (centralOriginalOrdinaryAmbientPair s hs).adjoint.coact H.val =
      H.val ⊗ₜ[ℂ] (1 : B) := by
  let P := centralOriginalOrdinaryAmbientPair s hs
  refine Submodule.span_induction
    (p := fun x _ ↦ P.adjoint.coact x = x ⊗ₜ[ℂ] (1 : B))
    ?_ ?_ ?_ ?_ H.property
  · rintro _ ⟨d, rfl⟩
    exact centralOriginalOrdinaryAdjoint_fixes_all_split s hs d
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, TensorProduct.add_tmul]
  · intro z x _ hx
    rw [map_smul, hx, TensorProduct.smul_tmul']

/-- The compact stabilizer acts trivially on the exact split-Cartan space
used in the ordinary inducing parameter. -/
theorem centralOriginalOrdinaryAdjoint_fixes_splitSpace
    {j b : ℕ} (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (Y : (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitSpace) :
    (centralOriginalOrdinaryAmbientPair s hs).adjoint.coact Y.val.val =
      Y.val.val ⊗ₜ[ℂ] (1 : B) := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  have hθY : complexificationLieEquiv (originalSymplecticCartanPair n).theta
      Y.val.val = -Y.val.val := by
    have hY := Module.End.mem_eigenspace_iff.mp Y.property
    change G.thetaCartan Y.val = (-1 : ℂ) • Y.val at hY
    rw [← G.theta_include, hY]
    simp
  have hspan : Y.val.val ∈ centralComplexSplitSpan s hs :=
    centralCommonCartan_theta_neg_mem_splitSpan s hs Y.val hθY
  exact centralOriginalOrdinaryAdjoint_fixes_splitSpan s hs ⟨Y.val.val, hspan⟩

end ClassicalFPP.SectionFour
