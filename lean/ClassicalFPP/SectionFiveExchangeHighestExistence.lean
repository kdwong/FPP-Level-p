import ClassicalFPP.SectionFiveExchangeOrderedLie
import ClassicalFPP.SectionFiveHighestDominance

/-! Highest rows exist in the actual finite local symplectic modules. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

/-- The existing highest-vector and coroot-integrality theorems produce
a dominant natural row in every nonzero finite symplectic module. -/
theorem exists_symplectic_dominant_highest_vector
    (n : ℕ) {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [Nontrivial M]
    [LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) M]
    [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) M] :
    ∃ μ : Weight (n + 1), Antitone μ ∧ ∃ v : M,
      IsHighestWeightVector (minusculeCartan (I := Fin (n + 1))) (minusculePositiveAlgebra n)
        (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v := by
  obtain ⟨b, e, H, hcoord, hpos, _, hpositive⟩ := exists_minusculePositiveAlgebra n
  obtain ⟨χ, v, hv⟩ := exists_highestWeightVector_positiveRootSubalgebra
    (V := M) (minusculeCartan (I := Fin (n + 1))) H
  obtain ⟨μ, hμ, hχ⟩ := highest_weight_is_dominant_row b e hcoord H
    (fun i ↦ (hpos i.val).mp (b.isPos_of_mem_support i.property)) χ v hv
  refine ⟨μ, hμ, v, ?_⟩
  simpa only [hpositive, hχ] using hv

/-- In the prescribed exchange order, the dominant row and its highest
vector are constructed from the original finite module. -/
theorem exists_exchange_dominant_highest_vector
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [Nontrivial M]
    [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M] :
    ∃ ν : Weight 2, ν 1 ≤ ν 0 ∧ ∃ u : M, u ≠ 0 ∧
      (∀ x y : ℂ, ⁅exchangeH x y, u⁆ = ((ν 0 : ℂ) * x + (ν 1 : ℂ) * y) • u) ∧
      ⁅exchangeE 0, u⁆ = 0 ∧ ⁅exchangeE 1, u⁆ = 0 := by
  let a := LieModule.toEnd ℂ exchangeLie M
  let f := a.comp exchangePlaneSwapLieEquiv.toLieHom
  letI : LieRingModule exchangeLie M := LieRingModule.compLieHom M f
  letI : LieModule ℂ exchangeLie M := LieModule.compLieHom M f
  obtain ⟨ν, hν, u, hu⟩ := exists_symplectic_dominant_highest_vector 1 (M := M)
  have hc (x y : ℂ) : a (exchangeH x y) u = ((ν 0 : ℂ) * x + (ν 1 : ℂ) * y) • u := by
    have h := (LieModule.mem_weightSpace _ _).mp hu.2.1 (minusculeDiagonal ![x, y])
    change a (exchangePlaneSwapLieEquiv (minusculeDiagonal ![x, y]).val) u = _ at h
    rw [exchangePlaneSwapLieEquiv_diagonal] at h
    simpa [minusculeRowWeight, Fin.sum_univ_two, minusculeDiagonal,
      minusculeCartanCoordinate_apply, SectionFour.symplecticLevi,
      SectionFour.symplecticLeviMatrix, Matrix.fromBlocks, Matrix.diagonal] using h
  have he (i : Fin 1 ⊕ Unit) : a (exchangePlaneSwapLieEquiv
      (minusculeSimpleSymplecticRoot 1 i)) u = 0 :=
    hu.2.2 _ (LieSubalgebra.subset_lieSpan ⟨i, rfl⟩)
  have he₀ : a (exchangeE 0) u = 0 := by
    simpa only [exchangePlaneSwapLieEquiv_simple, Sum.elim_inl] using he (.inl 0)
  have he₁ : a (exchangeE 1) u = 0 := by
    have h : (2 : ℂ) • a (exchangeE 1) u = 0 := by
      simpa only [exchangePlaneSwapLieEquiv_simple, Sum.elim_inr, map_smul,
        LinearMap.smul_apply] using he (.inr ())
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  exact ⟨ν, hν (by decide : (0 : Fin 2) ≤ 1), u, hu.1, hc, he₀, he₁⟩

end ClassicalFPP.SectionFive
