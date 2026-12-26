import ClassicalFPP.ProjectedParameterParabolic
import ClassicalFPP.LowestTypeShiftCompactCoroot
import ClassicalFPP.RestrictedPositiveRootMultiplicity
import ClassicalFPP.CompactHighestCoroot
import ClassicalFPP.StrictHalfSum

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1000000

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "B₀" => D.weightForm

include C in
/-- The compact half-sum is strictly positive on positive compact coroots. -/
theorem compactRho_coroot_pos (γ : D.h.root) (hγ : 0 < (γ.1 D.positiveElement).re) :
    0 < (D.rho (D.coroot γ)).re := by
  classical
  let S := derivedSeries ℂ P.k 1
  let J := D.h.comap (S).incl
  letI : HasCentralRadical ℂ P.k := P.compact_hasCentralRadical
  letI : J.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h
  letI : IsKilling ℂ S := isKilling_derivedSeries
  obtain ⟨H, e, he, hH⟩ :=
    PositiveCartan.exists_derivedElement_rootComparison D.h D.positiveElement
  have hreg (α : J.root) : (α.1 H).re ≠ 0 := by
    obtain ⟨β, rfl⟩ := e.surjective α
    rw [hH]
    exact D.regular β
  let T : PositiveCartan S := ⟨J, H, hreg⟩
  let j := PositiveCartan.derivedCartanIncl D.h
  have hρ : D.rho.comp j = T.rho := by
    have hs := compactPositiveRootSum_restrict_derivedCartan H hreg e he hH
    change (compactPositiveRootSum D).comp j = (2 : ℂ) • T.rho at hs
    change ((1 / 2 : ℂ) • compactPositiveRootSum D).comp j = T.rho
    rw [LinearMap.smul_comp, hs, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have hp : T.rootBase.IsPos (e γ) :=
    (T.rootBase_isPos_iff _).mpr ((hH γ).symm ▸ hγ)
  rw [D.coroot_eq_derivedCoroot γ (e γ) (he γ), ← LinearMap.comp_apply, hρ]
  change 0 < (T.rho (T.rootSystem.coroot (e γ))).re
  unfold PositiveCartan.rho
  rw [show Finset.univ.filter (fun β : J.root ↦ 0 < (β.1 H).re) =
    Finset.univ.filter T.rootBase.IsPos from
      Finset.filter_congr (fun β _ ↦ (T.rootBase_isPos_iff β).symm)]
  exact pairing_positive_halfSum T.rootSystem T.rootBase (e γ) hp

/-- A real shifted compact highest weight has a refining regular full
positive element in the compact Cartan. This choice induces the fixed
positive system on the compact roots. -/
theorem exists_positiveElement_for_shiftedCompactHighest
    (δ : CompactType A₀) (η : C.Weight) (hδ : D.IsHighestWeight δ η)
    (hx : C.IsRealWeight (η + 2 • D.rho)) :
    ∃ (K : D.h) (hK : ∀ α : Q.C.h.root, (α.1 (C.includeCompact K)).re ≠ 0),
      (∀ γ : D.h.root, 0 < (γ.1 K).re ↔ 0 < (γ.1 D.positiveElement).re) ∧
      C.IsDominantFor (C.fullCartanAtPositiveElement (C.includeCompact K) hK).rootBase
        (η + 2 • D.rho) := by
  let x := η + (2 : ℕ) • D.rho
  let T := P.compactTypePairLift C.ambientPoints δ
  let E : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv E.symm
  obtain ⟨v, hv, hH, hN⟩ := P.compactTypePairLift_highest C.ambientPoints D δ η hδ
  have hη := C.compactHighest_coroot_nonneg T.action η hv hH hN
  have hpos (γ : D.h.root) (hγ : 0 < (γ.1 D.positiveElement).re) :
      0 < B₀ x γ.1.toLinear := by
    have hh := C.compact_weightForm_root_eq_coroot x γ (C.realWeight_compactCoroot_real x hx γ)
    have hc : 0 < (x (D.coroot γ)).re := by
      have hρ := C.compactRho_coroot_pos γ hγ
      dsimp only [x]
      rw [LinearMap.add_apply, LinearMap.smul_apply]
      simp only [two_smul, Complex.add_re]
      linarith [hη γ hγ]
    have hroot : γ.1.toLinear ≠ 0 := by
      intro h
      have hz := LinearMap.congr_fun h (D.coroot γ)
      change γ.1 (D.coroot γ) = 0 at hz
      rw [D.coroot_normalized γ] at hz
      norm_num at hz
    have hh' := mul_pos hc (D.positive _ hroot)
    linarith
  obtain ⟨Y, _, hY⟩ := C.exists_projectedParameter_grading x
  obtain ⟨t, _, hreg, hsign⟩ := PositiveCartan.exists_refining_positiveElement Q.C.h
    (C.includeCompact Y) (C.includeCompact C.positiveElement)
    (fun α _ ↦ C.regular α (C.root_restrict_ne_zero α))
  let K := Y + (t : ℂ) • C.positiveElement
  have hK : ∀ α : Q.C.h.root, (α.1 (C.includeCompact K)).re ≠ 0 := by
    intro α
    simpa only [K, map_add, map_smul] using hreg α
  let S := C.fullCartanAtPositiveElement (C.includeCompact K) hK
  have hsg (α : Q.C.h.root) : S.rootBase.IsPos α ↔
      0 < B₀ x (C.root α) ∨ B₀ x (C.root α) = 0 ∧ Q.C.rootBase.IsPos α := by
    rw [S.rootBase_isPos_iff α]
    change 0 < (α.1 (C.includeCompact K)).re ↔ _
    rw [show C.includeCompact K = C.includeCompact Y +
      (t : ℂ) • C.includeCompact C.positiveElement by
        dsimp only [K]
        exact (C.includeCompact.map_add _ _).trans
          (congrArg (fun y ↦ C.includeCompact Y + y) (C.includeCompact.map_smul _ _)),
      hsign α, hY α, Complex.ofReal_re, ← C.positive_full α (C.root_restrict_ne_zero α)]
  have hKpos (γ : D.h.root) (hγ : 0 < (γ.1 D.positiveElement).re) :
      0 < (γ.1 K).re := by
    obtain ⟨α, hα⟩ := C.exists_full_root_restricting_to_compact γ
    have hp := hpos γ hγ
    rw [← hα] at hp
    have ha := (hsg α).mpr (Or.inl hp)
    have hh := (S.rootBase_isPos_iff α).mp ha
    change 0 < ((C.root α) K).re at hh
    simpa only [hα, LieModule.Weight.toLinear_apply] using hh
  refine ⟨K, hK, fun γ ↦ ⟨fun hγ ↦ ?_, hKpos γ⟩,
    hx, fun α hα ↦ ((hsg α).mp hα).elim le_of_lt (fun h ↦ h.1.ge)⟩
  by_contra! h
  have hn : (γ.1 D.positiveElement).re < 0 := lt_of_le_of_ne h (D.regular γ)
  obtain ⟨β, hβ⟩ := exists_opposite_compactRoot γ
  have hb (T : D.h) : β.1 T = -γ.1 T := LinearMap.congr_fun hβ T
  have hp := hKpos β (by rw [hb, Complex.neg_re]; exact neg_pos.mpr hn)
  rw [hb, Complex.neg_re] at hp
  linarith

end ClassicalFPP.BottomLayerCartan
