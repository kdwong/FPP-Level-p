import ClassicalFPP.TranslatedLowestSubquotient
import ClassicalFPP.SelectedLowestTypeCorrespondence

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.PairHecke TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => P.compactLiePair C.ambientPoints
local notation "R" => Q.C.rootSystem
local notation "B₀" => D.weightForm
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)

/-- If the shifted compact highest weight is orthogonal to the Levi
roots, the ordinary lowest-type norm has its minimum at the prescribed
weight. Equality forces equality of the compact highest weights. -/
theorem rightInduction_cost_le_of_central_shiftedWeight
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (hq : C.ContainsLambdaAParabolic «λ»)
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 →
      B₀ (μ + 2 • D.rho) (C.root α) = 0)
    (n : ℕ) (T : Representations.{u} K) [FiniteDimensional ℂ T.V] (hT : T.IsIrreducible)
    (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ x : D.h, T.action (x : P.k) v = η x • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    D.cost μ ≤ D.cost η ∧ (D.cost μ = D.cost η → η = μ) := by
  let x := μ + (2 : ℕ) • D.rho
  let Δ := η - μ
  obtain ⟨H, hH, hEval⟩ := C.exists_leviCentralCartan_representing_weight x «hλ».1.1 horth
  have hη := C.rightInduction_shiftedHighestWeight_isReal Z hZ τ ξ μ «λ»
    hτ hτocc hμ «hλ» n T hT η v hv hcart hpos f hf
  have hΔ : C.IsRealWeight Δ := by
    have he : Δ = (η + (2 : ℕ) • D.rho) - x := by dsimp [Δ, x]; abel
    rw [he]
    exact C.realWeightSpace.sub_mem hη «hλ».1.1
  obtain ⟨l, hl, _, _⟩ := C.rightInduction_leviCenter_grading Z lam hχ τ ξ hτ hτocc
    n T hT η v hv hcart hpos f hf
  have hα (α : Q.RadicalRoot) : 0 ≤ (C.root α.val H).re := by
    rw [← hEval _ (C.isRealWeight_root α.val)]
    exact «hλ».1.2 α.val trivial (C.isPos_of_positive_grading «λ» «hλ».2.1 hq α.val α.property)
  have hsum (L : List Q.RadicalRoot) : 0 ≤ ((L.map fun α ↦ C.root α.val H).sum).re := by
    induction L with
    | nil => simp
    | cons α L ih =>
      simpa only [List.map_cons, List.sum_cons, Complex.add_re] using add_nonneg (hα α) ih
  have hcross : 0 ≤ B₀ x Δ := by
    rw [hEval _ hΔ]
    change 0 ≤ (η H - μ H).re
    rw [hμ, hl H hH]
    exact hsum l
  have he : η + (2 : ℕ) • D.rho = x + Δ := by dsimp [x, Δ]; abel
  have hnorm : D.cost η = D.cost μ + 2 * B₀ x Δ + B₀ Δ Δ := by
    change B₀ (η + (2 : ℕ) • D.rho) (η + (2 : ℕ) • D.rho) = _
    rw [he]
    change B₀ (x + Δ) (x + Δ) = B₀ x x + 2 * B₀ x Δ + B₀ Δ Δ
    simp only [map_add, LinearMap.add_apply, D.symmetric.eq Δ x]
    ring
  have hnonneg : 0 ≤ B₀ Δ Δ := by
    by_cases h : Δ = 0
    · simp [h]
    · exact (D.positive _ h).le
  have hle : D.cost μ ≤ D.cost μ + 2 * B₀ x Δ :=
    le_add_of_nonneg_right (mul_nonneg zero_le_two hcross)
  refine ⟨(hle.trans (le_add_of_nonneg_right hnonneg)).trans_eq hnorm.symm, fun heq ↦ ?_⟩
  by_contra hne
  have hp := D.positive Δ (sub_ne_zero.mpr hne)
  exact (hle.trans_lt (lt_add_of_pos_right _ hp)).ne (heq.trans hnorm)

/-- When the shifted prescribed weight is orthogonal to the Levi
roots, every ordinary lowest inducing type has the prescribed weight. -/
theorem leviLowest_highestWeight_eq_of_central_shiftedWeight
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ σ : LeviCompactType B) (ξ ζ μ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hσ : C.IsLeviLowest Z σ ζ) (hμ : μ = ξ + C.noncompactShift)
    (hx : C.IsRealWeight (μ + 2 • D.rho))
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 →
      B₀ (μ + 2 • D.rho) (C.root α) = 0) :
    ζ = ξ := by
  let x := μ + (2 : ℕ) • D.rho
  let Δ := ζ - ξ
  obtain ⟨H, hH, hEval⟩ := C.exists_leviCentralCartan_representing_weight x hx horth
  let j := LieSubalgebra.inclusion Q.cartan_le_levi
  let a : Q.leviCenter := ⟨j (C.includeCompact H), hH⟩
  let s := lam (Q.leviCenterCartanInclusion a)
  have hs := (Q.hasLeviInfinitesimalCharacter_restrictions Z lam hχ).2 a
  have hscalar (c : ℂ) (v : Z.V) (hv : v ≠ 0)
      (he : Z.action (a : Q.l) v = c • v) : c = s :=
    (smul_left_injective ℂ hv) (he.symm.trans (hs v))
  obtain ⟨v, hv, he⟩ := C.exists_leviWeightVector_of_occurs Z τ ξ hτ hτocc
  obtain ⟨w, hw, he'⟩ := C.exists_leviWeightVector_of_occurs Z σ ζ hσ.2.1 hσ.1
  have hd := C.isRealWeight_sub_of_occurring_leviHighestWeights Z hZ τ σ ξ ζ
    hτ hσ.2.1 hτocc hσ.1
  have hcross : B₀ x Δ = 0 := by
    rw [hEval _ hd]
    change (ζ H - ξ H).re = 0
    rw [hscalar _ w hw (he' H), hscalar _ v hv (he H), sub_self, Complex.zero_re]
  have heq : ζ + C.noncompactShift + (2 : ℕ) • D.rho = x + Δ := by
    dsimp [x, Δ]
    rw [hμ]
    abel
  have hnorm : D.cost (ζ + C.noncompactShift) = D.cost μ + B₀ Δ Δ := by
    change B₀ (ζ + C.noncompactShift + (2 : ℕ) • D.rho)
      (ζ + C.noncompactShift + (2 : ℕ) • D.rho) = _
    rw [heq]
    change B₀ (x + Δ) (x + Δ) = B₀ x x + B₀ Δ Δ
    simp only [map_add, LinearMap.add_apply, D.symmetric.eq Δ x, hcross, add_zero, zero_add]
  have hdiff := C.shifted_cost_sub_eq_levi_cost_sub Z hZ lam hχ τ σ ξ ζ
    hτ hσ.2.1 hτocc hσ.1
  rw [← hμ, hnorm] at hdiff
  have hmin : C.leviCost ζ ≤ C.leviCost ξ := hσ.2.2 τ ξ hτocc hτ
  by_contra hne
  have hp := D.positive Δ (sub_ne_zero.mpr hne)
  rw [add_sub_cancel_left] at hdiff
  exact (not_lt_of_ge (sub_nonpos.mpr hmin)) (hp.trans_eq hdiff)

end ClassicalFPP.BottomLayerCartan
