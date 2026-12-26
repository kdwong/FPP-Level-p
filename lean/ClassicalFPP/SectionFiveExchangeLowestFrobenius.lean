import ClassicalFPP.SectionFiveExchangeFrobeniusTypes
import ClassicalFPP.SectionFiveExchangeHighestEmbedding
import ClassicalFPP.SectionFiveExchangeSymmetricFibreHom
import ClassicalFPP.LieIrreduciblePullbackEquiv
import ClassicalFPP.HighestWeightLine
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylWeightMultiplicity
import Mathlib.Tactic.Module

/-! The extremal weight line and uniqueness of the projected Frobenius map. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct DirectSum BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

theorem exchangeJointLowestLine
    {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    [LieModule.IsIrreducible ℂ exchangeLie U]
    (μ θ : Weight 2) (hθ₀ : θ 0 = max (μ 0) (μ 1))
    (hθ₁ : θ 1 = min (μ 0) (μ 1)) (v : U) (hv : v ≠ 0)
    (hH : ∀ x y : ℂ, ⁅exchangeH x y, v⁆ = ((θ 0 : ℂ) * x + (θ 1 : ℂ) * y) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0) :
    ∃ w : U, ∀ u : U, ⁅exchangeH 0 1, u⁆ = (μ 0 : ℂ) • u →
      ⁅exchangeH 1 0, u⁆ = (μ 1 : ℂ) • u → u ∈ ℂ ∙ w := by
  letI : Nontrivial U := nontrivial_of_ne v 0 hv
  let h := minusculeCartan (I := Fin 2)
  have hDiag (x y : ℂ) : (minusculeDiagonal ![y, x]).val = exchangeH x y := by
    apply Subtype.ext
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [exchangeH, exchangeCartan, minusculeDiagonal, SectionFour.symplecticLevi,
        SectionFour.symplecticLeviMatrix, Matrix.fromBlocks, Matrix.diagonal_apply]
  let d := LieModule.toEnd ℂ exchangeLie U
  have hLine (u : U)
      (h₀ : d (exchangeH 0 1) u = (θ 1 : ℂ) • u)
      (h₁ : d (exchangeH 1 0) u = (θ 0 : ℂ) • u) : u ∈ ℂ ∙ v := by
    let χ := minusculeRowWeight ![(θ 0 : ℂ), (θ 1 : ℂ)]
    have hv' := exchangeHighest_isHighestWeightVector (θ 0 : ℂ) (θ 1 : ℂ) v hv hH hE₀ hE₁
    have hir := lieIrreducible_pullback_equiv (M := U) exchangePlaneSwapLieEquiv
    let d' := d.comp exchangePlaneSwapLieEquiv.toLieHom
    letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U d'
    letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U d'
    letI : LieModule.IsIrreducible ℂ exchangeLie U := hir
    obtain ⟨_, _, H, _, _, hregular, hpositive⟩ := exists_minusculePositiveAlgebra 1
    have hv'' : IsHighestWeightVector h (minusculePositiveAlgebra 1) χ v := hv'
    rw [hpositive] at hv''
    have hLine := highestWeight_weightSpace_eq_span h H hregular χ v hv''
    rw [← hLine]
    apply (LieModule.mem_weightSpace _ _).mpr
    intro A
    let a : Fin 2 → ℂ := fun j ↦ A.val.val (.inl j) (.inl j)
    have hA : A = minusculeDiagonal a := by
      apply Subtype.ext
      exact minusculeCartan_eq_levi A
    rw [hA, minusculeRowWeight_diagonal]
    change d (exchangePlaneSwapLieEquiv (minusculeDiagonal a).val) u = _
    rw [exchangePlaneSwapLieEquiv_diagonal, exchangeH_linear, map_add, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, h₀, h₁]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  by_cases hμ : μ 0 ≤ μ 1
  · refine ⟨v, fun u h₀ h₁ ↦ hLine u ?_ ?_⟩
    · rw [hθ₁, min_eq_left hμ]
      exact h₀
    · rw [hθ₀, max_eq_right hμ]
      exact h₁
  · obtain ⟨B, s, _, hroot⟩ := exists_minusculeBase (r := 2)
    let α : h.root := (s.symm 0).val
    have hα (A : h) : α.1 A = minusculeCartanCoordinate 0 A - minusculeCartanCoordinate 1 A := by
      have h' := hroot (s.symm 0)
      rw [s.apply_symm_apply] at h'
      exact LinearMap.congr_fun h' A
    let H := IsKilling.coroot α.1
    have hHsub : H.val = exchangeH 0 1 - exchangeH 1 0 := by
      have ha : (Pi.single (0 : Fin 2) (1 : ℂ) - Pi.single (1 : Fin 2) (1 : ℂ)) = ![(1 : ℂ), -1] := by
        ext j
        fin_cases j <;> simp
      unfold H
      rw [minusculeDifference_coroot α 0 1 (by decide) hα, ha, hDiag, exchangeH_linear (-1) 1,
        one_smul, neg_one_smul, sub_eq_add_neg, add_comm]
    let ξ : Module.Dual ℂ h := α.1
    have hξ (A : h) : ξ A = minusculeCartanCoordinate 0 A - minusculeCartanCoordinate 1 A := hα A
    have ha := h.isNonZero_coe_root α
    obtain ⟨Y, E, F, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero ha
    have hY : Y = H.val := ht.h_eq_coroot ha he hf
    obtain ⟨q, hq⟩ := exists_linearEquiv_reflecting_cartan_action (V := U)
      h H E F (hY ▸ ht) ξ (IsKilling.root_apply_coroot ha)
      (fun A ↦ IsKilling.lie_eq_smul_of_mem_rootSpace he A)
      (fun A ↦ IsKilling.lie_eq_smul_of_mem_rootSpace hf A)
      (LieModule.isNilpotent_toEnd_of_mem_rootSpace (K := ℂ) (L := exchangeLie) (M := U) h ha he)
      (LieModule.isNilpotent_toEnd_of_mem_rootSpace (K := ℂ) (L := exchangeLie) (M := U) h
        (neg_ne_zero.mpr ha) hf)
    have hq₀ (u : U) : ⁅exchangeH 0 1, q u⁆ = q ⁅exchangeH 1 0, u⁆ := by
      have hh := hq (minusculeDiagonal ![(1 : ℂ), 0]) u
      rw [hDiag, hHsub, sub_lie, hξ] at hh
      rw [minusculeCartanCoordinate_diagonal, minusculeCartanCoordinate_diagonal] at hh
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_smul,
        sub_sub_cancel] using hh
    have hq₁ (u : U) : ⁅exchangeH 1 0, q u⁆ = q ⁅exchangeH 0 1, u⁆ := by
      have hh := hq (minusculeDiagonal ![(0 : ℂ), 1]) u
      rw [hDiag, hHsub, sub_lie, hξ] at hh
      have hχ : minusculeCartanCoordinate 0 (minusculeDiagonal ![(0 : ℂ), 1]) -
          minusculeCartanCoordinate 1 (minusculeDiagonal ![(0 : ℂ), 1]) = -1 := by
        rw [minusculeCartanCoordinate_diagonal, minusculeCartanCoordinate_diagonal]
        exact zero_sub (1 : ℂ)
      rw [hχ, neg_one_smul] at hh
      exact hh.trans (congrArg q (by abel))
    have hμ' : μ 1 ≤ μ 0 := le_of_lt (lt_of_not_ge hμ)
    refine ⟨q.symm v, fun u h₀ h₁ ↦ ?_⟩
    have h₀' : d (exchangeH 0 1) (q u) = (θ 1 : ℂ) • q u := by
      change ⁅exchangeH 0 1, q u⁆ = _
      rw [hq₀, h₁, map_smul, hθ₁, min_eq_right hμ']
    have h₁' : d (exchangeH 1 0) (q u) = (θ 0 : ℂ) • q u := by
      change ⁅exchangeH 1 0, q u⁆ = _
      rw [hq₁, h₀, map_smul, hθ₀, max_eq_left hμ']
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hLine (q u) h₀' h₁')
    exact Submodule.mem_span_singleton.mpr ⟨c, by
      simpa only [map_smul, LinearEquiv.symm_apply_apply] using congrArg q.symm hc⟩

theorem exchangeFrobeniusScalar
    {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U] (μ : Weight 2) :
    let G := ⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
    let W₂ := ⨂[ℂ] j : Fin 2, Sym[ℂ]^(μ j) (ℂ × ℂ)
    letI : AddCommGroup W₂ := Module.addCommMonoidToAddCommGroup ℂ
    letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
    letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
    letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ)
    letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ)
    ∀ (v : U)
      (_ : ∀ u : U, (∀ i : Fin 2, ⁅finiteSl2Generator i 2, u⁆ = (μ i : ℂ) • u) →
        u ∈ ℂ ∙ v)
      (f g : U →ₗ⁅ℂ,G⁆ W₂), f ≠ 0 → g ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ f = c • g := by
  intro G W₂
  letI : AddCommGroup W₂ := Module.addCommMonoidToAddCommGroup ℂ
  letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
  letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
  letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ)
  letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ)
  intro v hline f g hf hg
  let w := quaternionicResidualCoefficientHighest μ
  have hw := quaternionicResidualCoefficientHighest_ne_zero μ
  have hRead (h : U →ₗ⁅ℂ,G⁆ W₂) (hh : h ≠ 0) : ∃ a : ℂ, a • h v = w := by
    obtain ⟨j, hj, _⟩ := exchangeIndependent_frobenius_section μ h hh
    have hW (i : Fin 2) : ⁅finiteSl2Generator i 2, j w⁆ = (μ i : ℂ) • j w := by
      change ⁅finiteSl2Generator i 2, j w⁆ = _
      rw [← j.map_lie]
      change j (quaternionicSymmetricTensorLieAction μ (finiteSl2Generator i 2) w) = _
      rw [(quaternionicSymmetricTensor_primitive μ).2.1 i, map_smul]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hline (j w) hW)
    exact ⟨a, ((map_smul h a v).symm.trans (congrArg h ha)).trans (hj w)⟩
  obtain ⟨a, ha⟩ := hRead f hf
  obtain ⟨b, hb⟩ := hRead g hg
  have ha₀ : a ≠ 0 := fun h ↦ hw (by simpa only [h, zero_smul] using ha.symm)
  have hb₀ : b ≠ 0 := fun h ↦ hw (by simpa only [h, zero_smul] using hb.symm)
  let c := a⁻¹ * b
  refine ⟨c, mul_ne_zero (inv_ne_zero ha₀) hb₀, ?_⟩
  have hfg : f v = c • g v := by
    have h := congrArg (fun z : W₂ ↦ a⁻¹ • z) (ha.trans hb.symm)
    simpa only [smul_smul, inv_mul_cancel₀ ha₀, one_smul, c] using h
  apply sub_eq_zero.mp
  by_contra hh
  obtain ⟨d, hd⟩ := hRead (f - c • g) hh
  change d • (f v - c • g v) = w at hd
  rw [hfg, sub_self, smul_zero] at hd
  exact hw hd.symm

end ClassicalFPP.SectionFive
