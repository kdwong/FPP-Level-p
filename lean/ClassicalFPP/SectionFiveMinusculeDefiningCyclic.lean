import ClassicalFPP.SectionFiveMinusculeCoroots

/-! The first defining highest vector generates the entire symplectic module. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "g" => LieAlgebra.Symplectic.sp I ℂ
local notation "E" => (I ⊕ I → ℂ)
private local instance : LieRingModule g E := LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance : LieModule ℂ g E := LieModule.compLieHom E minusculeDefiningLieHom

/-- A difference root carries one positive defining basis vector to another. -/
theorem minusculeDifferenceRoot_basis_inl (i j : I) :
    ⁅minusculeDifferenceRoot i j, (Pi.single (.inl j) 1 : E)⁆ = Pi.single (.inl i) 1 := by
  change (minusculeDifferenceRoot i j).val.mulVec (Pi.single (.inl j) 1) = _
  ext (k | k) <;> simp [minusculeDifferenceRoot, SectionFour.symplecticLevi,
    SectionFour.symplecticLeviMatrix, Matrix.mulVec_single, Pi.single_apply, Matrix.single, eq_comm]

/-- The opposite long root carries a positive basis vector to its negative partner. -/
theorem minusculeNegativeLongRoot_basis_inl (i : I) :
    ⁅minusculeNegativeLongRoot i, (Pi.single (.inl i) 1 : E)⁆ =
      (1 / 2 : ℂ) • Pi.single (.inr i) 1 := by
  change (minusculeNegativeLongRoot i).val.mulVec (Pi.single (.inl i) 1) = _
  ext (k | k) <;> simp [minusculeNegativeLongRoot, Matrix.mulVec_single,
    Matrix.fromBlocks, Pi.single_apply, Matrix.single, eq_comm]

/-- Every positive defining basis vector generates the whole symplectic module. -/
theorem minusculeDefining_lieSpan_basis_eq_top (i : I) :
    LieSubmodule.lieSpan ℂ g {(Pi.single (.inl i) 1 : E)} = ⊤ := by
  let N := LieSubmodule.lieSpan ℂ g {(Pi.single (.inl i) 1 : E)}
  have hi : (Pi.single (.inl i) 1 : E) ∈ N := LieSubmodule.subset_lieSpan rfl
  have hpos (j : I) : (Pi.single (.inl j) 1 : E) ∈ N := by
    change (Pi.single (.inl j) 1 : E) ∈ N.toSubmodule
    have hm : ⁅minusculeDifferenceRoot j i, (Pi.single (.inl i) 1 : E)⁆ ∈ N.toSubmodule :=
      N.lie_mem (x := minusculeDifferenceRoot j i) hi
    exact (congrArg (fun w : E ↦ w ∈ N.toSubmodule)
      (minusculeDifferenceRoot_basis_inl j i)).mp hm
  have hneg (j : I) : (Pi.single (.inr j) 1 : E) ∈ N := by
    change (Pi.single (.inr j) 1 : E) ∈ N.toSubmodule
    have h := N.smul_mem (2 : ℂ) (N.lie_mem (x := minusculeNegativeLongRoot j) (hpos j))
    simpa only [minusculeNegativeLongRoot_basis_inl, smul_smul,
      show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] using h
  apply top_unique
  intro w _
  change w ∈ N
  rw [← Finset.univ_sum_single w]
  apply N.sum_mem
  intro j _
  have hj : (Pi.single j 1 : E) ∈ N := by
    cases j with
    | inl j => exact hpos j
    | inr j => exact hneg j
  simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using N.smul_mem (w j) hj

/-- The first positive defining basis vector has the prescribed first-box highest weight. -/
theorem minusculeDefining_first_highest (n : ℕ) :
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
      (Fin (n + 1) ⊕ Fin (n + 1) → ℂ) := LieRingModule.compLieHom _ minusculeDefiningLieHom
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
      (Fin (n + 1) ⊕ Fin (n + 1) → ℂ) := LieModule.compLieHom _ minusculeDefiningLieHom
    IsHighestWeightVector (minusculeCartan (I := Fin (n + 1))) (minusculePositiveAlgebra n)
      (minusculeSignedWeight (I := Fin (n + 1)) (.inl 0))
      (Pi.single (.inl 0) 1 : Fin (n + 1) ⊕ Fin (n + 1) → ℂ) := by
  refine ⟨minuscule_basis_ne_zero _, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
  · intro H
    exact minusculeDefining_weight H (.inl 0)
  · intro X hX
    induction hX using LieSubalgebra.lieSpan_induction with
    | mem X hX =>
      obtain ⟨a, rfl⟩ := hX
      cases a with
      | inl a =>
        change (minusculeDifferenceRoot a.castSucc a.succ).val.toLin'
          (Pi.single (.inl 0) 1) = 0
        exact minusculeDifferenceRoot_basis_zero _ _ _
          (by intro h; have he := Sum.inl.inj h; have := congrArg Fin.val he; simp at this)
          (by simp)
      | inr a =>
        exact minusculeLongRoot_basis_zero _ _ (by simp)
    | zero => exact zero_lie _
    | add X Y _ _ hX hY => simp only [add_lie, hX, hY, add_zero]
    | smul c X _ hX => simp only [smul_lie, hX, smul_zero]
    | lie X Y _ _ hX hY =>
      simpa only [hX, hY, lie_zero, add_zero] using
        (leibniz_lie X Y (Pi.single (.inl 0) (1 : ℂ) : Fin (n + 1) ⊕ Fin (n + 1) → ℂ)).symm

end ClassicalFPP.SectionFive
