import ClassicalFPP.LeviRadicalTranslation
import ClassicalFPP.LeviDeterminantPower
import ClassicalFPP.RightInductionProjectedNorm
import ClassicalFPP.RightInductionRealWeights
import ClassicalFPP.SelectedBottomLayerBoundaryGrading
import ClassicalFPP.OppositeComparisonImageIrreducible
import ClassicalFPP.DerivedZuckermanFiniteMultiplicity
import ClassicalFPP.PrescribedLeviAdmissibilityAndUniqueness
import ClassicalFPP.DeterminantShiftCompactType
import SharedGK.FiniteSources
import ClassicalFPP.CompactCoordinateHomEquiv

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule ClassicalFPP.PairHecke TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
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
    (Z : GKModule.{u} Q.leviPair) (s : ℂ)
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
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ μ₀ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε)
    (hroot : ∀ α : Q.RadicalRoot, ε ≤ B₀ (Q.rhoU.comp C.includeCompact) (C.root α.val))
    (htrans : μ = μ₀ + c • (Q.rhoU.comp C.includeCompact))
    (hlarge : D.cost μ₀ < 2 * c * ε)
    (T : GKModule.{u} K) [FiniteDimensional ℂ T.V] (hT : T.IsIrreducible)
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

/-- After a large radical translation, the determinant shift of an
ordinary lowest Levi type is lowest in any selected constituent in
which it occurs. At equal grade both ordinary costs differ by the same
amount as the corresponding Levi costs. -/
theorem selected_lowest_of_radical_translation
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible) {X : HarishChandraAction P V}
    (F : BottomLayerSubquotient Q Z X)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ μ₀ «λ» : C.Weight)
    (hτ : C.IsLeviLowest Z τ ξ) (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε)
    (hroot : ∀ α : Q.RadicalRoot, ε ≤ B₀ (Q.rhoU.comp C.includeCompact) (C.root α.val))
    (htrans : μ = μ₀ + c • (Q.rhoU.comp C.includeCompact))
    (hlarge : D.cost μ₀ < 2 * c * ε)
    (δ : CompactType A₀) (hδ : D.IsHighestWeight δ μ) (hδocc : δ.Occurs X.compactAction) :
    D.IsLowest X.compactAction δ := by
  refine ⟨hδocc, μ, hδ, ?_⟩
  intro σ η hσocc hσ
  by_cases hgrade : (μ C.compactGrading).re < (η C.compactGrading).re
  · let T := P.compactTypePairLift C.ambientPoints σ
    letI : FiniteDimensional ℂ T.V := Module.Finite.equiv ULift.moduleEquiv.symm
    obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D σ η hσ
    obtain ⟨f, hf⟩ := C.exists_selectedCompactTypeHom Z F σ hσocc
    exact (C.rightInduction_cost_gt_of_radical_translation Z hZ lam hχ τ ξ μ μ₀ «λ»
      hτ.2.1 hτ.1 hμ «hλ» c ε hc hε hroot htrans hlarge T
      (P.compactTypePairLift_irreducible C.ambientPoints σ) η v hv hcart hpos f hf hgrade).le
  · obtain ⟨υ, ζ, hυocc, hυ, he⟩ :=
      C.selected_highestWeight_inverse_of_prescribed_grading_bound Eₐ Eₗ Z F lam hχ
        τ ξ hτ.2.1 hτ.1 μ hμ σ η hσ hσocc (le_of_not_gt hgrade)
    have hcost := C.shifted_cost_sub_eq_levi_cost_sub Z hZ lam hχ τ υ ξ ζ hτ.2.1 hυ hτ.1 hυocc
    rw [← hμ, ← he] at hcost
    apply sub_nonneg.mp
    rw [hcost]
    exact sub_nonneg.mpr (hτ.2.2 υ ζ hυocc hυ)

/-- A large determinant power realizes the determinant shift of a
specified lowest Levi type as an actual lowest type of an irreducible
ambient Harish--Chandra subquotient. -/
theorem exists_lowestAmbientSubquotient_of_determinantPower
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible) (hZHC : Z.IsHarishChandra)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ a : C.Weight)
    (hτ : C.IsLeviLowest Z τ ξ) (ha : C.IsLeviLambdaA ξ a) :
    let ω := Q.rhoU.comp C.includeCompact
    ∃ (n : ℕ) (δ : CompactType A₀) (Y : GKModule.{u} P.pairCoordinates) (hY : Y.IsHarishChandra),
      let Zₙ := Q.determinantPowerLevi Z n
      let μ := ξ + (2 * (n : ℝ)) • ω + C.noncompactShift
      let «λ» := (a + (2 * (n : ℝ)) • ω) + ω
      let X : HarishChandraAction P Y.V := ⟨Y.coaction, Y.action, hY⟩
      X.IsIrreducible ∧ Nonempty (BottomLayerSubquotient Q Zₙ X) ∧
      D.IsLowest X.compactAction δ ∧ D.IsHighestWeight δ μ ∧
      C.IsLambdaA μ «λ» ∧ C.ContainsLambdaAParabolic «λ» := by
  let ω := Q.rhoU.comp C.includeCompact
  let μ₀ := ξ + C.noncompactShift
  obtain ⟨ε, n, hε, hroot, hthresh⟩ := C.exists_radical_translation_threshold ξ a ha
  obtain ⟨«hλ'», hq, hcost⟩ := hthresh n le_rfl
  let c : ℝ := 2 * n
  let Zₙ := Q.determinantPowerLevi Z n
  let χ := radicalTranslationCharacter (Q := Q) n
  let τₙ := characterTwistLeviType χ.value τ
  let ξₙ := ξ + c • ω
  let μ := ξₙ + C.noncompactShift
  let «λ» := (a + c • ω) + ω
  let lamₙ := lam + (2 * (n : ℂ)) • Q.rhoU
  have hμ : μ = μ₀ + c • ω := by dsimp [μ, ξₙ, μ₀]; abel
  have «hλ» : C.IsLambdaA μ «λ» := hμ.symm ▸ «hλ'»
  have hτₙ : C.IsLeviLowest Zₙ τₙ ξₙ :=
    (C.determinantPowerLevi_lowest_iff Z hZ lam hχ n τ ξ).mpr hτ
  have hχₙ : Q.HasLeviInfinitesimalCharacter Zₙ lamₙ :=
    Q.determinantPowerLevi_hasLeviInfinitesimalCharacter Z lam n hχ
  have haₙ : C.IsLeviLambdaA ξₙ («λ» - ω) := C.isLeviLambdaA_of_weightShift μ ξₙ «λ» «hλ» hq rfl
  have hdom := C.determinantShift_compactDominant_of_leviLambdaA Eₗ τₙ ξₙ «λ»
    hτₙ.2.1 haₙ «hλ».2.1 hq
  obtain ⟨δ, hδ⟩ := C.exists_compactType_of_dominant_determinantShift τₙ ξₙ hτₙ.2.1 hdom Eₗ
  let I := Q.rightCohomologicalInduction Q.degree Zₙ
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI := τₙ.action
  letI := Zₙ.coaction
  letI := δ.action
  letI := I.coaction
  obtain ⟨e⟩ := C.exists_ambientMultiplicityEquiv_leviMultiplicity Eₐ.summand Eₐ.internal Eₐ.finite
    Eₗ.summand Eₗ.internal Eₗ.finite Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq
    Zₙ lamₙ hχₙ δ τₙ ξₙ hδ hτₙ.2.1 hτₙ.1
  obtain ⟨f, hf⟩ := hτₙ.1
  have hf₀ : (e.symm f).toLinearMap ≠ 0 := by
    intro hz
    have hh : e.symm f = 0 := Hom.ext (LinearMap.congr_fun hz)
    exact hf (congrArg Hom.toLinearMap (e.symm.injective (hh.trans e.symm.map_zero.symm)))
  obtain ⟨Y, S, i, q, hYirr, hi, hqY, b, _, hb⟩ :=
    I.exists_irreducible_subquotient_preserving_compact_type C.ambientPoints
      δ.action δ.simple.2 (e.symm f) hf₀
  letI := S.coaction
  letI := Y.coaction
  have hδY : δ.Occurs Y.coaction := by
    refine ⟨(toComoduleHom (morphism_intertwines q)).comp b, ?_⟩
    intro hz
    letI := δ.simple.1
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin δ.dim → ℂ)
    exact hv (hb ((LinearMap.congr_fun hz v).trans ((linearMap q).comp b.toLinearMap).map_zero.symm))
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal {Eₗ.trivial}
  have hZₙfin (F : Type u) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
      (dF : TauCeti.Comodule ℂ B F) : letI := dF; letI := Zₙ.coaction; Module.Finite ℂ (Hom ℂ B F Zₙ.V) := by
    have hfin := characterTwist_finiteMultiplicities χ.value Z.coaction
      (fun σ ↦ (Z.admissible hZHC) σ.dim σ.action σ.simple)
    exact finite_hom_finite_source Zₙ.coaction
      (fun m c hs ↦ hfin ⟨m, c, hs⟩) F dF
  have hs := C.normalizedLevi_grading_of_occurring_highestWeight Zₙ lamₙ hχₙ τₙ ξₙ hτₙ.2.1 hτₙ.1
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have hY : Y.IsHarishChandra :=
    harishChandra_of_separating_points C.ambientPoints
      C.ambient_isLinearlyReductive hYirr (M := I) ⟨S, i, q, hi, hqY⟩
      (fun m dF _ ↦ by
        let eF : ULift.{u} (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) := ULift.moduleEquiv
        letI := dF
        letI := transport dF eF
        letI := C.finite_rightInduction_compactHom_of_inducing_grading Zₙ _ hs hZₙfin
          Q.degree _ (transport dF eF)
        exact Module.Finite.equiv (compactCoordinateHomEquiv dF I.coaction))
  let X : HarishChandraAction P Y.V := ⟨Y.coaction, Y.action, hY⟩
  let F : BottomLayerSubquotient Q Zₙ X := ⟨S, i, q, hi, hqY⟩
  have hZₙ : Zₙ.IsIrreducible := isIrreducible_determinantPowerLevi Z hZ n
  have hX : X.IsIrreducible := hYirr
  have hlow := C.selected_lowest_of_radical_translation Eₐ Eₗ Zₙ hZₙ F lamₙ hχₙ
    τₙ ξₙ μ μ₀ «λ» hτₙ rfl «hλ» c ε (by positivity) hε hroot hμ hcost δ hδ hδY
  exact ⟨n, δ, Y, hY, hX, ⟨F⟩, hlow, hδ, «hλ», hq⟩

end ClassicalFPP.BottomLayerCartan
