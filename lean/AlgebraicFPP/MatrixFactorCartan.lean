import AlgebraicFPP.Symplectic.WeightedTrace
import AlgebraicFPP.Symplectic.FibreCartan
import AlgebraicFPP.CompactIdealCoefficient

/-! Restricting the full Cartan to one matrix ideal in a reductive Levi. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 740000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PolarRestriction.MatrixFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {S : Type} [LieRing S] [LieAlgebra ℂ S] {n : ℕ}
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (a : Fin n → D.h)
  (ha : ∀ i, LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact (a i)) =
    e (single i i 1,0))

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "f" => (LieHom.fst ℂ (M) S).comp e.symm.toLieHom
local notation "g₂" => (LieHom.snd ℂ (M) S).comp e.symm.toLieHom
local notation "k" => (j).toLinearMap.comp C.includeCompact

variable [IsLieAbelian Q.C.h]

include ha in
theorem diagonal (H : Q.C.h) : ((f) ((j) H)).IsDiag := by
  have hc (i : Fin n) : ⁅single i i (1 : ℂ),(f) ((j) H)⁆ = 0 := by
    have hu : (f) ((j) (C.includeCompact (a i))) = single i i 1 := by
      rw [ha]
      exact congrArg Prod.fst (e.symm_apply_apply _)
    rw [← hu,← (f).map_lie,← (j).map_lie,LieModule.IsTrivial.trivial,map_zero,map_zero]
  intro i l hil
  have h := hc i
  rw [Ring.lie_def,sub_eq_zero] at h
  have h' := congrArg (fun A : M ↦ A i l) h
  simpa only [single_mul_apply_same,one_mul,mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hil)] using h'

include ha in
theorem cartan_combination (Y : D.h) (hY : (g₂) ((k) Y) = 0) :
    Y = ∑ i, (f) ((k) Y) i i • a i := by
  let X := (f) ((k) Y)
  have hX : X.IsDiag := diagonal C e a ha (C.includeCompact Y)
  have hk : Function.Injective (k) := by
    intro U V h
    have hu : (C.includeCompact U).val = (C.includeCompact V).val :=
      congrArg (fun x : Q.l ↦ x.val) h
    rw [C.include_eq,C.include_eq] at hu
    exact Subtype.ext (Subtype.ext hu)
  apply hk
  rw [map_sum]
  apply e.symm.injective
  rw [map_sum]
  have hi (i : Fin n) : e.symm ((k) (a i)) = (single i i 1,0) := by
    change e.symm ((j) (C.includeCompact (a i))) = _
    rw [ha,e.symm_apply_apply]
  have hs (i : Fin n) : e.symm ((k) (X i i • a i)) =
      X i i • (single i i (1 : ℂ), (0 : S)) := by
    rw [map_smul,map_smul,hi]
  change e.symm ((k) Y) = ∑ i, e.symm ((k) (X i i • a i))
  refine Eq.trans (b := ∑ i, X i i • (single i i (1 : ℂ), (0 : S))) ?_
    (Finset.sum_congr rfl (fun i _ ↦ (hs i).symm))
  apply Prod.ext
  · change X = _
    rw [Prod.fst_sum]
    calc
      X = Matrix.diagonal (diag X) := hX.diagonal_diag.symm
      _ = ∑ i, single i i (diag X i) := (sum_single_eq_diagonal _).symm
      _ = _ := by simp [X,smul_single]
  · change (g₂) ((k) Y) = _
    rw [hY,Prod.snd_sum]
    simp

include ha in
theorem trace_cartan (ζ : Dual ℂ D.h) (Y : D.h) (hY : (g₂) ((k) Y) = 0) :
    weightedTrace (fun i ↦ ζ (a i)) ((f) ((k) Y)) = ζ Y := by
  conv_rhs => rw [cartan_combination C e a ha Y hY]
  simp [weightedTrace,mul_comm]

end ClassicalFPP.PolarRestriction.MatrixFactor
