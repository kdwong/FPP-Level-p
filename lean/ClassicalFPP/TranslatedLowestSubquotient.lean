import SharedGK.Modules.Basic
import ClassicalFPP.LeviRadicalTranslation
import ClassicalFPP.LeviDeterminantPower
import ClassicalFPP.RightInductionProjectedNorm
import ClassicalFPP.RightInductionRealWeights
import ClassicalFPP.SelectedBottomLayerBoundaryGrading
import ClassicalFPP.OppositeComparisonImageIrreducible
import ClassicalFPP.DerivedZuckermanFiniteMultiplicity
import ClassicalFPP.PrescribedLeviAdmissibilityAndUniqueness
import ClassicalFPP.DeterminantShiftCompactType
import ClassicalFPP.CompactCoordinateHomEquiv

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

include C in
/-- Scalar inducing grading and admissibility imply finite compact
multiplicities in the actual derived right induction. -/
theorem finite_rightInduction_compactHom_of_inducing_grading
    (Z : Representations.{u} Q.leviPair) (s : ℂ)
    (hs : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s • z)
    (hZ : ∀ (F : Type u) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
      (c : TauCeti.Comodule ℂ B F), letI := c; letI := Z.coaction; Module.Finite ℂ (Hom ℂ B F Z.V))
    (n : ℕ) (F : Type u) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (c : TauCeti.Comodule ℂ A F) :
    letI := c; letI := (Q.rightCohomologicalInduction n Z).coaction
    Module.Finite ℂ (Hom ℂ A F (Q.rightCohomologicalInduction n Z).V) := by
  have hcenter := LieAlgebra.center_eq_bot («R» := ℂ) (L := ℂ ⊗[ℝ] g₀)
  have hfin := Q.normalizedCoinduced_finiteCompactMultiplicity Z C.ambientPoints C.leviPoints s hs hZ
  have h := P.pairCoordinates.finite_zuckermanDerived_compactHom C.ambientPoints
    (P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential hcenter)
    Q.compactPairRestriction C.leviPoints P.preservesBracket Q.ambient_preservesBracket
    P.injective_inclusion P.adjoint_differential Q.ambient_adjoint_differential
    (Q.ambientPair.inclusion_conjugateTangent Q.ambient_preservesBracket Q.ambient_adjoint_differential hcenter)
    C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
    (Q.normalizedCoinduced.{u, u, u} Z) hfin n F c
  exact h

/-- A sufficiently large translation along the restricted radical
half-sum makes every strictly higher-grade type more costly than the
prescribed shift. The bound is uniform over the induced compact types. -/
theorem rightInduction_cost_gt_of_radical_translation
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ μ₀ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε)
    (hroot : ∀ α : Q.RadicalRoot, ε ≤ B₀ (Q.rhoU.comp C.includeCompact) (C.root α.val))
    (htrans : μ = μ₀ + c • (Q.rhoU.comp C.includeCompact))
    (hlarge : D.cost μ₀ < 2 * c * ε)
    (T : Representations.{u} K) [FiniteDimensional ℂ T.V] (hT : T.IsIrreducible)
    (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A₁ : D.h, T.action (A₁ : P.k) v = η A₁ • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction Q.degree Z)) (hf : f ≠ 0)
    (hgrade : (μ C.compactGrading).re < (η C.compactGrading).re) :
    D.cost μ < D.cost η := by
  let ω := Q.rhoU.comp C.includeCompact
  let Δ := η - μ
  let x₀ := μ₀ + 2 • D.rho
  have hη := C.rightInduction_shiftedHighestWeight_isReal Z hZ τ ξ μ «λ» hτ hτocc hμ «hλ»
    Q.degree T hT η v hv hcart hpos f hf
  have hr : C.IsRealWeight Δ := by
    have he : Δ = (η + 2 • D.rho) - (μ + 2 • D.rho) := by dsimp [Δ]; abel
    rw [he]
    exact C.realWeightSpace.sub_mem hη «hλ».1.1
  obtain ⟨H, hH, hEval⟩ := C.exists_leviCentralCartan_representing_weight ω
    C.isRealWeight_rhoU C.weightForm_rhoU_root_eq_zero
  obtain ⟨l, hl, _, hnil⟩ := C.rightInduction_leviCenter_grading Z lam hχ τ ξ hτ hτocc
    Q.degree T hT η v hv hcart hpos f hf
  have hne : l ≠ [] := by
    intro h
    apply hgrade.ne
    simpa only [hμ] using hnil.mpr h
  have hle : ε ≤ B₀ ω Δ := by
    rw [hEval Δ hr]
    change ε ≤ (η H - μ H).re
    rw [hμ, hl H hH]
    have hα (α : Q.RadicalRoot) : ε ≤ (C.root α.val H).re := by
      rw [← hEval _ (C.isRealWeight_root α.val)]
      exact hroot α
    have hsum (w : List Q.RadicalRoot) : 0 ≤ ((w.map fun α ↦ C.root α.val H).sum).re := by
      induction w with
      | nil => simp
      | cons α w ih =>
        simpa only [List.map_cons, List.sum_cons, Complex.add_re] using
          add_nonneg (hε.le.trans (hα α)) ih
    cases l with
    | nil => exact (hne rfl).elim
    | cons α w =>
      rw [List.map_cons, List.sum_cons, Complex.add_re]
      exact (hα α).trans (le_add_of_nonneg_right (hsum w))
  have hμ₁ : μ + 2 • D.rho = x₀ + c • ω := by
    rw [htrans]
    change μ₀ + c • ω + 2 • D.rho = μ₀ + 2 • D.rho + c • ω
    abel
  have hη₁ : η + 2 • D.rho = (x₀ + Δ) + c • ω := by
    rw [show η + 2 • D.rho = (μ + 2 • D.rho) + Δ by dsimp [Δ]; abel, hμ₁]
    abel
  have hnorm : D.cost η - D.cost μ =
      B₀ (x₀ + Δ) (x₀ + Δ) - D.cost μ₀ + 2 * c * B₀ ω Δ := by
    change B₀ (η + 2 • D.rho) (η + 2 • D.rho) - B₀ (μ + 2 • D.rho) (μ + 2 • D.rho) =
      B₀ (x₀ + Δ) (x₀ + Δ) - B₀ x₀ x₀ + 2 * c * B₀ ω Δ
    rw [hη₁, hμ₁]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      D.symmetric.eq x₀ ω, D.symmetric.eq Δ ω]
    ring
  have hnn : 0 ≤ B₀ (x₀ + Δ) (x₀ + Δ) := by
    by_cases he : x₀ + Δ = 0
    · simp [he]
    · exact (D.positive _ he).le
  have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 * c by positivity)
  apply sub_pos.mp
  rw [hnorm, sub_add_eq_add_sub]
  exact sub_pos.mpr ((hlarge.trans_le hmul).trans_le (le_add_of_nonneg_left hnn))

end ClassicalFPP.BottomLayerCartan
