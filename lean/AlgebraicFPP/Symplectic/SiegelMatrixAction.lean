import AlgebraicFPP.Symplectic.PairActionMatrix
import ClassicalFPP.SectionFiveQuaternionicSiegelPairComparison

/-! Compact matrix entries and the adjoint action on the quaternionic Siegel algebra. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
private local instance siegelActionOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "U" => originalQuaternionicSiegelPair p q
local notation "E" => quaternionicSiegelMatrixCoordinates p q
local notation "V" => compactUnitaryFactorUniversal p q
local notation "C₁" => compactUnitaryFactorCoordinates p q
local notation "X" => quaternionicSiegelDefiningGKModule p q

theorem compactUnitaryUniversal_map (f : (S) → ℂ) (hf : f 0 = 0) :
    (V).val.map f = unitaryBlockDiagonal
      (fun i j ↦ f ((C₁).topEntry i j)) (fun i j ↦ f ((C₁).bottomEntry i j)) := by
  rw [compactUnitaryFactorUniversal_coordinate_entries]
  change ((Matrix.fromBlocks (C₁).topEntry 0 0 (C₁).bottomEntry).map f).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm = _
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [unitaryBlockDiagonal, Matrix.fromBlocks, hf]

theorem compactUnitaryUniversal_point (k : WithConv ((S) →ₐ[ℂ] ℂ)) :
    (V).val.map k.ofConv =
      unitaryBlockDiagonal ((C₁).points k).1.val ((C₁).points k).2.val := by
  rw [compactUnitaryUniversal_map p q k.ofConv (map_zero _)]
  exact congrArg₂ unitaryBlockDiagonal
    (Matrix.ext fun i j ↦ ((C₁).topEvaluation k i j).symm)
    (Matrix.ext fun i j ↦ ((C₁).bottomEvaluation k i j).symm)

theorem siegelMatrix_inclusion (D : AlgebraicGroupLieAlgebra ℂ (S)) :
    (E) ((U).inclusion D) = unitaryBlockDiagonal
      (fun i j ↦ tangentFunctional (S) D ((C₁).topEntry i j))
      (fun i j ↦ tangentFunctional (S) D ((C₁).bottomEntry i j)) := by
  refine ((E).apply_symm_apply ((compactUnitaryMatrixPair p q).inclusion D)).trans ?_
  rw [← compactUnitaryUniversal_map p q (tangentFunctional (S) D) (map_zero _)]
  exact Matrix.ext (compactUnitaryMatrixPair_inclusion_entry p q D)

theorem siegelMatrix_adjoint (k : WithConv ((S) →ₐ[ℂ] ℂ)) (Y : quaternionicSiegelComplexLie p q) :
    (E) (atPoint k.ofConv (U).adjoint Y) =
      unitaryBlockDiagonal ((C₁).points k).1.val ((C₁).points k).2.val * (E) Y *
        unitaryBlockDiagonal (((C₁).points k).1⁻¹).val (((C₁).points k).2⁻¹).val := by
  let b : Module.Basis (Fin (p + q)) ℂ (X).V := Pi.basisFun ℂ _
  let Ψ := (C₁).points
  let D (u : WithConv ((S) →ₐ[ℂ] ℂ)) := unitaryBlockDiagonal (Ψ u).1.val (Ψ u).2.val
  have act (x : quaternionicSiegelComplexLie p q) :
      LinearMap.toMatrix b b ((X).action x) = (E) x :=
    quaternionicSiegelDefiningGKModule_action p q x
  have he (u : WithConv ((S) →ₐ[ℂ] ℂ)) :
      LinearMap.toMatrix b b (atPoint u.ofConv (X).coaction) = D u :=
    (quaternionicSiegelDefiningGKModule_compact p q u.ofConv).trans
      (compactUnitaryUniversal_point p q u)
  have hi : D k⁻¹ = unitaryBlockDiagonal ((Ψ k).1⁻¹).val ((Ψ k).2⁻¹).val := by
    exact congrArg (fun z : UnitaryCompactMatrixGroup p q ↦ unitaryBlockDiagonal z.1.val z.2.val)
      (map_inv Ψ k)
  exact (act _).symm.trans
    ((pairModule_point_adjoint_matrix (P := U) (X) b k Y).trans
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (he k) (act Y)) ((he k⁻¹).trans hi)))

end ClassicalFPP.SectionFive
