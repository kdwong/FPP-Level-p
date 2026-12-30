import AlgebraicFPP.UnitaryLowestGrade
import AlgebraicFPP.HighestGradeLine
import AlgebraicFPP.DiagonalCharacter
import AlgebraicFPP.UnitaryAngularWeight

/-! The compact lowest type of a datum of length one. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)

theorem single_entry (h : d.length = 1) (i : Fin (p+q)) :
    d.lowestWeight.matrixEntry i = (d.angularWeight (finSumFinEquiv.symm i) : ℂ) := by
  haveI : Subsingleton (Fin d.length) := by rw [h]; infer_instance
  have hn (k l : Fin d.length) : ¬ k < l := fun e ↦ e.ne (Subsingleton.elim _ _)
  have hz (s) (k) : d.noncompactShift s k = 0 := by
    simp [UnitaryBlockDatum.noncompactShift,hn]
  unfold UnitaryWeight.matrixEntry
  cases (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).symm i with
  | inl j => simp only [Sum.elim_inl,← d.angularWeight_top,hz,add_zero]
  | inr j => simp only [Sum.elim_inr,← d.angularWeight_bottom,hz,add_zero]

/-- Both compact rows are scalar when the block datum has length one.
The character is exactly the unshifted angular character. -/
theorem single_angular_type (hc : C.HasStandardCompactTypes)
    (hd : d.IsValid) (h : d.length = 1) :
    let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
    letI := τ.action
    ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧ ∀ T : K,
      RationalComodule.lieAction (B := ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) T v =
        d.angularTrace 0 (C.compactMatrixMap T) • v := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  letI := τ.action
  let ρ := RationalComodule.lieAction (B := ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ)
  have hz : C.compactMatrixMap 0 = heightMatrix d := by
    rw [map_zero,heightMatrix]
    have he (i : Fin (p+q)) : blockHeight d i = 0 := by
      have hi := (d.coordinateBlock i).isLt
      have hi' := hi.trans_le h.le
      unfold blockHeight
      rw [show (d.coordinateBlock i).val = 0 by omega]
      simp
    simp [he]
  obtain ⟨v,hv,hg,he⟩ := C.lowest_grade hc d hd 0 hz
  refine ⟨v,hv,fun T ↦ ?_⟩
  have hs (X : K) : ∃ z : ℂ, ρ X v = z • v :=
    HighestGrade.scalar_of_central ρ hg X (zero_lie _)
  have hm (b : (I) → ℂ) : ∃ X, C.compactMatrixMap X = diagonal b :=
    (C.compactMatrixMap_range _).mpr (fun i j hij ↦
      diagonal_apply_ne _ (fun e ↦ hij (congrArg _ e)))
  obtain ⟨X,hX⟩ := hm (C.compactMatrixMap T).diag
  have e := DiagonalCharacter.diagonal_action C.compactMatrixMap
    C.compactMatrixMap_injective hm ρ v hs T X hX
  change ρ T v = _
  rw [e]
  change RationalComodule.lieAction (B := ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) X v = _
  rw [he X _ hX]
  simp [single_entry h,UnitaryBlockDatum.angularTrace,PolarRestriction.weightedTrace,diag_apply]

end UnitaryMatrixCoordinates

end ClassicalFPP
