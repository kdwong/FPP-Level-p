import ClassicalFPP.SectionFiveExchangeHighestEmbedding
import ClassicalFPP.SectionFiveCompactPrefix

/-! The two local lower bounds by the existing compact prefix theorem. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [Nontrivial M]
  [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M]
  [LieModule.IsIrreducible ℂ exchangeLie M]

/-- An actual independent-plane weight (l,k) lies below the corresponding
prefixes of the exchange highest row. These inequalities quote the earlier
compact prefix bound and do not assume a branching formula. -/
theorem exchangeHighest_independent_weight_bounds
    (μ : Weight 2) (v w : M) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvH : ∀ u z : ℂ, ⁅exchangeH u z, v⁆ = ((μ 0 : ℂ) * u + (μ 1 : ℂ) * z) • v)
    (hvE₀ : ⁅exchangeE 0, v⁆ = 0) (hvE₁ : ⁅exchangeE 1, v⁆ = 0)
    (k l : ℕ) (hF : ⁅exchangeH 1 0, w⁆ = (l : ℂ) • w)
    (hE : ⁅exchangeH 0 1, w⁆ = (k : ℂ) • w) :
    l ≤ μ 0 ∧ k + l ≤ μ 0 + μ 1 := by
  let a := LieModule.toEnd ℂ exchangeLie M
  have hF' : a (exchangeH 1 0) w = (l : ℂ) • w := hF
  have hE' : a (exchangeH 0 1) w = (k : ℂ) • w := hE
  have hsum : a (exchangeH 1 1) w = ((k + l : ℕ) : ℂ) • w := by
    have hH : exchangeH 1 1 = exchangeH 1 0 + exchangeH 0 1 := by
      simpa only [one_smul] using exchangeH_linear 1 1
    have ha : a (exchangeH 1 0 + exchangeH 0 1) w =
        a (exchangeH 1 0) w + a (exchangeH 0 1) w :=
      congrArg (fun D : Module.End ℂ M ↦ D w) (a.map_add (exchangeH 1 0) (exchangeH 0 1))
    calc
      a (exchangeH 1 1) w = a (exchangeH 1 0) w + a (exchangeH 0 1) w :=
        (congrArg (fun X : exchangeLie ↦ a X w) hH).trans ha
      _ = (l : ℂ) • w + (k : ℂ) • w := congrArg₂ (fun x y : M ↦ x + y) hF' hE'
      _ = ((k + l : ℕ) : ℂ) • w := by
        rw [← add_smul]
        congr 1
        simp only [Nat.cast_add, add_comm]
  have hp₀ := exchangeHighest_isHighestWeightVector (μ 0 : ℂ) (μ 1 : ℂ) v hv hvH hvE₀ hvE₁
  have hi := lieIrreducible_pullback_equiv (M := M) exchangePlaneSwapLieEquiv
  have hrow : ![(μ 0 : ℂ), (μ 1 : ℂ)] = (fun i : Fin 2 ↦ (μ i : ℂ)) := by
    funext i
    fin_cases i <;> rfl
  have he₁ : exchangePlaneSwapLieEquiv (minusculePrefixElement 2 1).val = exchangeH 1 0 := by
    simpa [minusculePrefixElement] using
      exchangePlaneSwapLieEquiv_diagonal (fun i : Fin 2 ↦ if i.val < 1 then 1 else 0)
  have he₂ : exchangePlaneSwapLieEquiv (minusculePrefixElement 2 2).val = exchangeH 1 1 := by
    simpa [minusculePrefixElement] using
      exchangePlaneSwapLieEquiv_diagonal (fun i : Fin 2 ↦ if i.val < 2 then 1 else 0)
  let f := a.comp exchangePlaneSwapLieEquiv.toLieHom
  letI : LieRingModule exchangeLie M := LieRingModule.compLieHom M f
  letI : LieModule ℂ exchangeLie M := LieModule.compLieHom M f
  letI : LieModule.IsIrreducible ℂ exchangeLie M := hi
  have hp : IsHighestWeightVector (minusculeCartan (I := Fin 2)) (minusculePositiveAlgebra 1)
      (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v := by
    simpa only [hrow] using hp₀
  have h₁ : LieModule.toEnd ℂ exchangeLie M (minusculePrefixElement 2 1).val w = (l : ℂ) • w := by
    change a (exchangePlaneSwapLieEquiv (minusculePrefixElement 2 1).val) w = _
    rw [he₁]
    exact hF'
  have h₂ : LieModule.toEnd ℂ exchangeLie M (minusculePrefixElement 2 2).val w = ((k + l : ℕ) : ℂ) • w := by
    change a (exchangePlaneSwapLieEquiv (minusculePrefixElement 2 2).val) w = _
    rw [he₂]
    exact hsum
  have hb₁ := (minuscule_prefix_spectral_bounds (n := 1) μ v hp 1).2 (l : ℂ) w hw h₁
  have hb₂ := (minuscule_prefix_spectral_bounds (n := 1) μ v hp 2).2 ((k + l : ℕ) : ℂ) w hw h₂
  have hr₁ : (l : ℝ) ≤ (μ 0 : ℝ) := by
    simpa [Fin.sum_univ_two, Complex.natCast_re] using hb₁
  have hr₂ : ((k + l : ℕ) : ℝ) ≤ (μ 0 : ℝ) + (μ 1 : ℝ) := by
    simpa [Fin.sum_univ_two, Complex.natCast_re] using hb₂
  exact ⟨by exact_mod_cast hr₁, by exact_mod_cast hr₂⟩

end ClassicalFPP.SectionFive
