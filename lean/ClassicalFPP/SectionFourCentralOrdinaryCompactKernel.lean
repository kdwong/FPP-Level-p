import ClassicalFPP.SectionFourCentralOrdinaryCompactPair
import ClassicalFPP.SectionFourCentralOrdinaryCompactEvaluation
import ClassicalFPP.CoordinateKernelUniversalFactor

/-! The full compact stabilizer is the scheme-theoretic adjoint stabilizer. -/

noncomputable section

open Matrix LieAlgebra Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  {S : Type} [CommRing S] [Algebra ℂ S]

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "B" => ℂ ⊗[ℝ] O
local notation "Idx" => Fin n ⊕ Fin n

/-- A complex algebraic point of the original compact group that fixes
the actual central split element factors through the full compact
stabilizer quotient. -/
theorem exists_centralOriginalOrdinaryCompact_factor
    (p : A →ₐ[ℂ] S)
    (hp : Commute ((compactComplexDefiningMatrix n).map p)
      ((symplecticComplexification (centralRegularComplexSplit s hs)).val.map
        (algebraMap ℂ S))) :
    ∃ e : B →ₐ[ℂ] S,
      e.comp (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom = p := by
  let X := (compactComplexDefiningMatrix n).map p
  have hX : X ∈ Matrix.symplecticGroup (Fin n) S :=
    SymplecticGroup.map_mem
      (SymplecticGroup.mem_iff'.mpr (compactComplexDefiningMatrix_symplectic n)) p
  have hO : X.transpose * X = 1 := by
    have h := congrArg (fun M : Matrix Idx Idx A ↦ M.map p)
      (compactComplexDefiningMatrix_orthogonal n)
    simpa only [Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one _ (map_zero p) (map_one p)] using h
  have hReal :
      (symplecticComplexification (centralRegularComplexSplit s hs)).val.map
          (algebraMap ℂ S) =
        (centralRegularRealSplit s hs).val.map (algebraMap ℝ S) := by
    rw [centralRegularComplexSplit, symplecticComplexification_tmul, one_smul]
    ext i j
    change algebraMap ℂ S ((centralRegularRealSplit s hs).val i j : ℂ) =
      algebraMap ℝ S ((centralRegularRealSplit s hs).val i j)
    exact IsScalarTower.algebraMap_apply ℝ ℂ S _
  have hBlock : toSymplecticBlocks n S
      ((centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ S)) =
        (centralRegularRealSplit s hs).val.map (algebraMap ℝ S) := by
    change toSymplecticBlocks n S
      (((toSymplecticBlocks n ℝ).symm (centralRegularRealSplit s hs).val).map
        (algebraMap ℝ S)) = _
    rw [← toSymplecticBlocks_map]
    exact congrArg (fun M : Matrix Idx Idx ℝ ↦ M.map (algebraMap ℝ S))
      ((toSymplecticBlocks n ℝ).apply_symm_apply (centralRegularRealSplit s hs).val)
  have hF : X * toSymplecticBlocks n S
      ((centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ S)) * X.transpose =
        toSymplecticBlocks n S
          ((centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ S)) := by
    rw [hBlock]
    exact (orthogonal_preserves_form_iff_commute _ _ hO).mpr (hReal ▸ hp)
  let eR : O →ₐ[ℝ] S := centralOriginalOrdinaryCompactEval s hs X hX hO hF
  let e : B →ₐ[ℂ] S := AlgHom.liftEquiv ℝ ℂ O S eR
  have heMatrix : (centralOriginalOrdinaryComplexGenericMatrix s hs).map e = X := by
    ext i j
    change e ((1 : ℂ) ⊗ₜ[ℝ] centralOriginalOrdinaryGenericMatrix s hs i j) = X i j
    dsimp only [e]
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact congrArg (fun M : Matrix Idx Idx S ↦ M i j)
      (centralOriginalOrdinaryCompactEval_matrix s hs X hX hO hF)
  have he : e.comp (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom = p := by
    apply compactComplexCoordinate_ext n
    rw [centralOriginalOrdinaryComplexGenericMatrix_restriction,
      Matrix.map_map] at heMatrix
    exact heMatrix
  exact ⟨e, he⟩

/-- The complexified quotient by the full compact split-element
stabilizer has exactly the adjoint fixing ideal as its kernel. Thus the
disconnected components are retained scheme-theoretically. -/
theorem centralOriginalOrdinaryComplexRestriction_kernel :
    RingHom.ker
        (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom.toRingHom =
      OrdinaryInduction.SRV.vectorFixingIdeal
        ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
        (centralRegularComplexSplit s hs) := by
  change RingHom.ker
      (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom.toRingHom =
        originalAdjointStabilizerIdeal n (centralRegularComplexSplit s hs)
  apply coordinate_kernel_eq_of_factors
  · exact centralOriginalOrdinaryVectorFixingIdeal_le_kernel s hs
  · intro T _ _ p hp
    have hfix := (originalAdjointStabilizerIdeal_le_ker_iff n
      (centralRegularComplexSplit s hs) p).mp hp
    have hcomm := (originalAdjoint_specialize_fixed_iff n p
      (centralRegularComplexSplit s hs)).mp hfix
    exact exists_centralOriginalOrdinaryCompact_factor s hs p hcomm

end ClassicalFPP.SectionFour
