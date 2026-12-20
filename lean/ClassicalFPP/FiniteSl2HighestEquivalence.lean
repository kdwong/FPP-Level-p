import ClassicalFPP.FiniteDirectSumCompleteReducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLowering

/-! Highest-weight uniqueness for independent rank-one factors, by the existing triangular-generation theorem. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped DirectSum

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "A" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "G" => (⨁ _ : I, A)
local notation "B" => TauCeti.slFinTwoBasis ℂ

/-- The standard raising, lowering and Cartan generators in a prescribed factor. -/
def finiteSl2Generator (i : I) (k : Fin 3) : G := DirectSum.of (fun _ : I ↦ A) i (B k)

private theorem lowering_commutes (i j : I) :
    ⁅finiteSl2Generator i 1, finiteSl2Generator j 1⁆ = 0 := by
  by_cases hij : i = j
  · subst j; exact lie_self _
  · exact DirectSum.lie_of_of_ne (fun _ : I ↦ A) hij _ _

private theorem cartan_sum_lowering (i : I) :
    ⁅∑ j : I, finiteSl2Generator j 2, finiteSl2Generator i 1⁆ =
      (-2 : ℂ) • finiteSl2Generator i 1 := by
  rw [sum_lie, Finset.sum_eq_single i]
  · let j := DirectSum.lieAlgebraOf ℂ I (fun _ : I ↦ A) i
    have he := congrArg j (TauCeti.lie_slFinTwoBasis_two_one ℂ)
    rw [j.map_lie, map_neg, map_smul] at he
    change ⁅j (B 2), j (B 1)⁆ = (-2 : ℂ) • j (B 1)
    simpa only [neg_smul] using he
  · intro j _ hji
    exact DirectSum.lie_of_of_ne (fun _ : I ↦ A) hji _ _
  · simp

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (DirectSum I (fun _ : I ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) V]
  [LieModule ℂ (DirectSum I (fun _ : I ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) V]
  [AddCommGroup W] [Module ℂ W]
  [LieRingModule (DirectSum I (fun _ : I ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) W]
  [LieModule ℂ (DirectSum I (fun _ : I ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) W]

private def commonScalarSubalgebra (u : V) (v : W) : LieSubalgebra ℂ G where
  carrier := {X | ∃ c : ℂ, ⁅X, u⁆ = c • u ∧ ⁅X, v⁆ = c • v}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro X Y ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
    exact ⟨c + d, by rw [add_lie, hc, hd, add_smul], by rw [add_lie, hc', hd', add_smul]⟩
  smul_mem' := by
    rintro a X ⟨c, hc, hc'⟩
    exact ⟨a * c, by rw [smul_lie, hc, smul_smul], by rw [smul_lie, hc', smul_smul]⟩
  lie_mem' := by
    rintro X Y ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
    refine ⟨0, ?_, ?_⟩
    · simp only [lie_lie, hc, hd, lie_smul, smul_smul, zero_smul]
      rw [mul_comm d c, sub_self]
    · simp only [lie_lie, hc', hd', lie_smul, smul_smul, zero_smul]
      rw [mul_comm d c, sub_self]

/-- Two irreducible modules for independent rank-one factors with primitive
vectors of the same tuple of highest weights admit an equivalence carrying
one specified vector to the other. -/
theorem exists_finite_sl2_equiv_of_same_highest
    [LieModule.IsIrreducible ℂ G V] [LieModule.IsIrreducible ℂ G W]
    (lam : I → ℂ) (u : V) (v : W) (hu : u ≠ 0) (hv : v ≠ 0)
    (hHu : ∀ i : I, ⁅finiteSl2Generator i 2, u⁆ = lam i • u)
    (hHv : ∀ i : I, ⁅finiteSl2Generator i 2, v⁆ = lam i • v)
    (hEu : ∀ i : I, ⁅finiteSl2Generator i 0, u⁆ = 0)
    (hEv : ∀ i : I, ⁅finiteSl2Generator i 0, v⁆ = 0) :
    ∃ e : V ≃ₗ⁅ℂ,G⁆ W, e u = v := by
  let n := LieSubalgebra.lieSpan ℂ G (Set.range (fun i : I ↦ finiteSl2Generator i 1))
  let b := commonScalarSubalgebra (I := I) u v
  let H : G := ∑ i : I, finiteSl2Generator i 2
  have hF (i : I) : finiteSl2Generator i 1 ∈ n :=
    LieSubalgebra.subset_lieSpan (Set.mem_range_self i)
  have hE (i : I) : finiteSl2Generator i 0 ∈ b :=
    ⟨0, by simpa only [zero_smul] using hEu i, by simpa only [zero_smul] using hEv i⟩
  have hH (i : I) : finiteSl2Generator i 2 ∈ b := ⟨lam i, hHu i, hHv i⟩
  have hstep (i : I) (k : Fin 3) : finiteSl2Generator i k ∈ n.toSubmodule ⊔ b.toSubmodule := by
    fin_cases k
    · exact Submodule.mem_sup_right (hE i)
    · exact Submodule.mem_sup_left (hF i)
    · exact Submodule.mem_sup_right (hH i)
  have hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤ := by
    apply top_unique
    intro X hX
    clear hX
    induction X using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of i X =>
      let j := DirectSum.lieAlgebraOf ℂ I (fun _ : I ↦ A) i
      have he := congrArg j ((B).sum_repr X)
      simp only [map_sum, map_smul] at he
      change j X ∈ n.toSubmodule ⊔ b.toSubmodule
      rw [← he]
      exact Submodule.sum_mem _ (fun k _ ↦ Submodule.smul_mem _ _ (hstep i k))
    | add X Y hX hY => exact Submodule.add_mem _ hX hY
  have hnspan : n.toSubmodule = Submodule.span ℂ (Set.range (fun i : I ↦ finiteSl2Generator i 1)) := by
    apply LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero
    rintro X ⟨i, rfl⟩ Y ⟨j, rfl⟩
    exact lowering_commutes i j
  have hn : n.toSubmodule ≤ (LieModule.toEnd ℂ G G H).eigenspace (-2) := by
    rw [hnspan]
    apply Submodule.span_le.mpr
    rintro X ⟨i, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (cartan_sum_lowering i)
  have hn' : n.toSubmodule ≤ ⨆ _ : PUnit.{1}, (LieModule.toEnd ℂ G G H).eigenspace (-(2 : ℂ)) :=
    hn.trans (le_iSup (fun _ : PUnit.{1} ↦ (LieModule.toEnd ℂ G G H).eigenspace (-(2 : ℂ))) PUnit.unit)
  have hHu' : ⁅H, u⁆ = (∑ i : I, lam i) • u := by
    change ⁅∑ i : I, finiteSl2Generator i 2, u⁆ = _
    simp only [sum_lie, hHu, Finset.sum_smul]
  have hHv' : ⁅H, v⁆ = (∑ i : I, lam i) • v := by
    change ⁅∑ i : I, finiteSl2Generator i 2, v⁆ = _
    simp only [sum_lie, hHv, Finset.sum_smul]
  exact exists_lieModuleEquiv_of_same_highestWeight n b hspan H (fun _ : PUnit.{1} ↦ 2)
    (fun _ ↦ by norm_num) hn' (∑ i : I, lam i) u v hu hv hHu' hHv' (fun _ hY ↦ hY)

end ClassicalFPP
