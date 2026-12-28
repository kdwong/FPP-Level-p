import ClassicalFPP.LeviInfinitesimalParameter
import ClassicalFPP.LowestTypePositiveSystem
import ClassicalFPP.PrescribedLeviNilradicalSubquotient
import ClassicalFPP.ProjectedParameterPair
import ClassicalFPP.RightInductionProjectedNorm
import ClassicalFPP.SelectedBottomLayerRealization
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCPrescribedLeviNilradicalSubquotient
import AlgebraicFPP.HCSelectedCompactTypeHom
import AlgebraicFPP.HCPrescribedLeviLowestCohomologySurvival
import AlgebraicFPP.HCSelectedBottomLayerRealization

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u
variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q) (X : Langlands.HarishChandra.HC.{u} ρX.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B₀" => D.weightForm

/-- The projection attached to a lowest compact type bounds from below
the projected norm of every occurring ambient compact type. The
parabolic in this comparison is the centralizer parabolic. -/
theorem projectedNorm_le_of_lowest_at_centralizer_hc
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (δ : CompactType A₀) (μ «λ» : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 → B₀ «λ» (C.root α) = 0)
    (κ : CompactType A₀) (η ν : C.Weight)
    (hκ : D.IsHighestWeight κ η) (hocc : κ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (b : Q.C.rootSystem.Base) (hb : ∀ α : Q.C.h.root, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α)
    (hη : C.IsDominantFor b (η + 2 • D.rho))
    (hν : C.IsProjectionFor b
      (η + 2 • D.rho - (fullHalfSumFor (Q := Q) b).comp C.includeCompact) ν) :
    B₀ «λ» «λ» ≤ B₀ ν ν ∧
      (B₀ ν ν = B₀ «λ» «λ» → ν = «λ») := by
  have hredA := C.ambient_isLinearlyReductive
  have hredB := C.levi_isLinearlyReductive
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C.ambientPoints hredA
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition C.leviPoints hredB
  obtain ⟨L, τ, ξ, _, ψ, hL, hsub, hoccL, hτ, hshift, _, _, hψ, _⟩ :=
    C.exists_prescribedLeviNilradicalSubquotient_of_gradedExactness_hc X hX
      (fun _ ↦ hredB) δ μ «λ» hδ hlow.1 «hλ» hq
      (C.prescribedLevi_gradedExactness_of_lowest_hc X hredA hredB δ μ «λ» hlow hδ «hλ» hq)
  obtain ⟨lam, hlam⟩ := Q.exists_leviInfinitesimalParameter L ψ hψ
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Q.compactLeviTangent_finiteDimensional
  obtain ⟨⟨F⟩, _, _, _⟩ := C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient_hc
    X C.leviConnected Eₐ Eₗ hredA hredB hX δ μ «λ» hlow hδ «hλ» hq
    L lam hlam hL hsub τ ξ hτ hshift hoccL
  let T := P.compactTypePairLift C.ambientPoints κ
  let e : T.V ≃ₗ[ℂ] (Fin κ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨f, hf⟩ := C.exists_selectedCompactTypeHom_hc L F κ hocc
  obtain ⟨v, hv, hvH, hvN⟩ := P.compactTypePairLift_highest C.ambientPoints D κ η hκ
  obtain ⟨hle, heq⟩ := C.rightInduction_projectedNorm_le_at_central_parameter L lam hlam
    τ ξ μ «λ» hτ hoccL hshift «hλ» hq horth Q.degree T
    (P.compactTypePairLift_irreducible C.ambientPoints κ) η v hv hvH hvN f hf b hb ν hη hν
  exact ⟨hle, fun h ↦ (heq h).1⟩

set_option maxHeartbeats 1050000 in
/-- The projected norm comparison from an ordinary lowest type, with
the actual compact stabilizer of its projected parameter. -/
theorem projectedNorm_le_of_lowest_of_stabilizerFor_hc
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (δ : CompactType A₀) (μ «λ» : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ)
    («hλ» : C.IsLambdaA μ «λ») (hne : «λ» ≠ 0)
    (hp : AlgebraicPointsSeparate (C.projectedParameterCompactStabilizer «λ»))
    (hc : ∀ e : C.projectedParameterCompactStabilizer «λ», e * e = e → e = 0 ∨ e = 1)
    (κ : CompactType A₀) (η ν : C.Weight)
    (hκ : D.IsHighestWeight κ η) (hocc : κ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (b : Q.C.rootSystem.Base) (hb : ∀ α : Q.C.h.root, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α)
    (hη : C.IsDominantFor b (η + 2 • D.rho))
    (hν : C.IsProjectionFor b
      (η + 2 • D.rho - (fullHalfSumFor (Q := Q) b).comp C.includeCompact) ν) :
    B₀ «λ» «λ» ≤ B₀ ν ν ∧ (B₀ ν ν = B₀ «λ» «λ» → ν = «λ») := by
  let C₁ := C.projectedParameterBottomLayerCartan «λ» «hλ».2.1 hne hp hc
  let Q₁ := C.projectedParameterParabolic «λ» «hλ».2.1 hne
  have hμ₁ : C₁.IsLambdaA μ «λ» := «hλ»
  have hq₁ : C₁.ContainsLambdaAParabolic «λ» :=
    C.projectedParameterBottomLayerCartan_contains «λ» «hλ».2.1 hne hp hc
  have horth : ∀ α : Q₁.C.h.root, (α.1 Q₁.grading).re = 0 → B₀ «λ» (C₁.root α) = 0 :=
    C.projectedParameterBottomLayerCartan_levi_orthogonal «λ» «hλ».2.1 hne
  have ht (α : Q.C.h.root) : C₁.thetaRootPerm α = C.thetaRootPerm α := by
    apply Q.C.rootSystem.root.injective
    exact (C₁.thetaRootPerm_weight α).trans (C.thetaRootPerm_weight α).symm
  exact C₁.projectedNorm_le_of_lowest_at_centralizer_hc X hX δ μ «λ» hδ hlow hμ₁ hq₁ horth
    κ η ν hκ hocc b (fun α ↦ (congrArg b.IsPos (ht α)).to_iff.trans (hb α)) hη hν

/-- The projected norm comparison from an ordinary lowest type, with
the actual compact stabilizer of its projected parameter. -/
theorem projectedNorm_le_of_lowest_of_stabilizer_hc
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (δ : CompactType A₀) (μ «λ» : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ)
    («hλ» : C.IsLambdaA μ «λ») (hne : «λ» ≠ 0)
    (hp : AlgebraicPointsSeparate (C.projectedParameterCompactStabilizer «λ»))
    (hc : ∀ e : C.projectedParameterCompactStabilizer «λ», e * e = e → e = 0 ∨ e = 1)
    (κ : CompactType A₀) (η ν : C.Weight)
    (hκ : D.IsHighestWeight κ η) (hocc : κ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hν : C.IsLambdaA η ν) :
    B₀ «λ» «λ» ≤ B₀ ν ν ∧ (B₀ ν ν = B₀ «λ» «λ» → ν = «λ») := by
  have hρ : (fullHalfSumFor (Q := Q) Q.C.rootBase).comp C.includeCompact =
      C.rho (fun _ ↦ True) := by
    rw [show fullHalfSumFor (Q := Q) Q.C.rootBase = Q.C.rho from
      signedFullRootWeight_positive_eq_rho (Q := Q), C.rho_comp_includeCompact]
  apply C.projectedNorm_le_of_lowest_of_stabilizerFor_hc X hX δ μ «λ» hδ hlow «hλ» hne hp hc
    κ η ν hκ hocc Q.C.rootBase C.thetaRootPerm_isPos_iff
    ⟨hν.1.1, fun α hα ↦ hν.1.2 α trivial hα⟩
  rw [hρ]
  exact ⟨⟨hν.2.1.1, fun α hα ↦ hν.2.1.2 α trivial hα⟩,
    fun x hx ↦ hν.2.2 x ⟨hx.1, fun α _ hα ↦ hx.2 α hα⟩⟩

/-- Two lowest compact types with an admissible common positive system
have the same projected parameter. It suffices to realize the actual
compact stabilizers of their nonzero projected parameters. -/
theorem lowestTypes_commonProjection_hc
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (δ κ : CompactType A₀) (μ η «λ» ν : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hκ : D.IsHighestWeight κ η)
    (hmin : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hmin' : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction κ)
    («hλ» : C.IsLambdaA μ «λ») (hν : C.IsLambdaA η ν)
    (hp : ∀ a : C.Weight, a = «λ» ∨ a = ν →
      a ≠ 0 → AlgebraicPointsSeparate (C.projectedParameterCompactStabilizer a))
    (hc : ∀ a : C.Weight, a = «λ» ∨ a = ν → a ≠ 0 →
      ∀ e : C.projectedParameterCompactStabilizer a, e * e = e → e = 0 ∨ e = 1) :
    ν = «λ» := by
  have hfirst : B₀ «λ» «λ» ≤ B₀ ν ν := by
    by_cases h : «λ» = 0
    · simp only [h, map_zero]
      by_cases hn : ν = 0
      · simp [hn]
      · exact (D.positive ν hn).le
    · exact (C.projectedNorm_le_of_lowest_of_stabilizer_hc X hX δ μ «λ» hδ hmin «hλ» h
        (hp «λ» (Or.inl rfl) h) (hc «λ» (Or.inl rfl) h) κ η ν hκ hmin'.1 hν).1
  have hsecond : B₀ ν ν ≤ B₀ «λ» «λ» := by
    by_cases h : ν = 0
    · simp only [h, map_zero]
      by_cases hn : «λ» = 0
      · simp [hn]
      · exact (D.positive «λ» hn).le
    · exact (C.projectedNorm_le_of_lowest_of_stabilizer_hc X hX κ η ν hκ hmin' hν h
        (hp ν (Or.inr rfl) h) (hc ν (Or.inr rfl) h) δ μ «λ» hδ hmin.1 «hλ»).1
  by_cases h : «λ» = 0
  · by_contra hn
    have hpν := D.positive ν (hn ∘ fun hν₀ ↦ hν₀.trans h.symm)
    simp only [h, map_zero] at hsecond
    exact (not_lt_of_ge hsecond) hpν
  · exact (C.projectedNorm_le_of_lowest_of_stabilizer_hc X hX δ μ «λ» hδ hmin «hλ» h
      (hp «λ» (Or.inl rfl) h) (hc «λ» (Or.inl rfl) h) κ η ν hκ hmin'.1 hν).2
      (le_antisymm hsecond hfirst)

/-- In the common-positive-system case the two lowest types have the
same grading for the original parabolic. -/
theorem lowestTypes_grading_eq_of_commonPositiveSystem_hc
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (δ κ : CompactType A₀) (μ η «λ» ν : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hκ : D.IsHighestWeight κ η)
    (hmin : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hmin' : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction κ)
    («hλ» : C.IsLambdaA μ «λ») (hν : C.IsLambdaA η ν) (hq : C.ContainsLambdaAParabolic «λ»)
    (hp : ∀ a : C.Weight, a = «λ» ∨ a = ν →
      a ≠ 0 → AlgebraicPointsSeparate (C.projectedParameterCompactStabilizer a))
    (hc : ∀ a : C.Weight, a = «λ» ∨ a = ν → a ≠ 0 →
      ∀ e : C.projectedParameterCompactStabilizer a, e * e = e → e = 0 ∨ e = 1) :
    η C.compactGrading = μ C.compactGrading := by
  have h := C.lowestTypes_commonProjection_hc X hX δ κ μ η «λ» ν hδ hκ hmin hmin' «hλ» hν hp hc
  exact (C.grading_eq_of_same_lambdaA μ η «λ» «hλ» (h ▸ hν) hq).symm

set_option maxHeartbeats 2000000 in
/-- The projections of two ordinary lowest types agree even when
their shifted parameters require different full positive systems.
Only the compact stabilizers for the corresponding projected
parameters enter the comparison. -/
theorem lowestTypes_proj_eq_of_stabilizers_hc
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (δ κ : CompactType A₀) (μ η «λ» : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hκ : D.IsHighestWeight κ η)
    (hmin : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hmin' : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction κ)
    («hλ» : C.IsLambdaA μ «λ») (hη : C.IsRealWeight (η + 2 • D.rho))
    (hp : ∀ a : C.Weight, C.IsRealWeight a → a ≠ 0 →
      AlgebraicPointsSeparate (C.projectedParameterCompactStabilizer a))
    (hc : ∀ a : C.Weight, C.IsRealWeight a → a ≠ 0 →
      ∀ e : C.projectedParameterCompactStabilizer a, e * e = e → e = 0 ∨ e = 1) :
    ∃ b : Q.C.rootSystem.Base,
      (∀ α : Q.C.h.root, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α) ∧
      C.IsDominantFor b (η + 2 • D.rho) ∧
      C.IsProjectionFor b
        (η + 2 • D.rho - (fullHalfSumFor (Q := Q) b).comp C.includeCompact) «λ» := by
  obtain ⟨K, hK, hkpos, hdom⟩ := C.exists_positiveElement_for_shiftedCompactHighest κ η hκ hη
  let E := C.includeCompact K
  let T := C.fullCartanAtPositiveElement E hK
  let b := T.rootBase
  have hb (α : Q.C.h.root) : b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α := by
    refine (T.rootBase_isPos_iff (C.thetaRootPerm α)).trans
      (Iff.trans ?_ (T.rootBase_isPos_iff α).symm)
    change 0 < (Q.C.rootSystem.root (C.thetaRootPerm α) (C.includeCompact K)).re ↔
      0 < (Q.C.rootSystem.root α (C.includeCompact K)).re
    rw [C.thetaRootPerm_weight, LinearMap.comp_apply, C.thetaCartan_include]
  have hρ : C.IsRealWeight ((fullHalfSumFor (Q := Q) b).comp C.includeCompact) :=
    C.rootSpan_restrict_real (signedFullRootWeight_mem_rootSpan (Q := Q) _)
  obtain ⟨ν, hν⟩ := C.exists_isProjectionFor b _ (C.realWeightSpace.sub_mem hη hρ)
  have hforward (hn : «λ» ≠ 0) : B₀ «λ» «λ» ≤ B₀ ν ν ∧ (B₀ ν ν = B₀ «λ» «λ» → ν = «λ») :=
    C.projectedNorm_le_of_lowest_of_stabilizerFor_hc X hX δ μ «λ» hδ hmin «hλ» hn
      (hp «λ» «hλ».2.1.1 hn) (hc «λ» «hλ».2.1.1 hn) κ η ν hκ hmin'.1 b hb hdom hν
  have hreverse (hn : ν ≠ 0) : B₀ ν ν ≤ B₀ «λ» «λ» := by
    let Q' := C.projectedParameterParabolicAtPositiveElement E hK ν hν.1 hn
    let C' := C.projectedParameterBottomLayerCartanAtPositiveElement E hK K rfl hkpos
      ν hν.1 hn (hp ν hν.1.1 hn) (hc ν hν.1.1 hn)
    have hρ' : C'.rho (fun _ ↦ True) = (fullHalfSumFor (Q := Q) b).comp C.includeCompact := by
      rw [← C'.rho_comp_includeCompact]
      exact congrArg (fun ρ : Module.Dual ℂ Q.C.h ↦ ρ.comp C.includeCompact)
        (C.fullCartanAtPositiveElement_rho E hK)
    have hν' : C'.IsLambdaA η ν := by
      refine ⟨⟨hdom.1, fun α _ hα ↦ hdom.2 α hα⟩, ?_⟩
      rw [hρ']
      exact ⟨⟨hν.1.1, fun α _ hα ↦ hν.1.2 α hα⟩,
        fun x hx ↦ hν.2 x ⟨hx.1, fun α hα ↦ hx.2 α trivial hα⟩⟩
    have hroot (α : Q'.C.h.root) : (α.1 Q'.grading).re = B₀ ν (C'.root α) :=
      (congrArg Complex.re (C.projectedParameterCompactGrading_root ν α)).trans
        (Complex.ofReal_re _)
    have hq' : C'.ContainsLambdaAParabolic ν := by
      intro α hα
      exact le_trans hα (le_of_eq (hroot α).symm)
    have hzero (α : Q'.C.h.root) (hα : (α.1 Q'.grading).re = 0) :
        B₀ ν (C'.root α) = 0 :=
      (hroot α).symm.trans hα
    have ht (α : Q.C.h.root) : C'.thetaRootPerm α = C.thetaRootPerm α := by
      apply Q.C.rootSystem.root.injective
      exact (C'.thetaRootPerm_weight α).trans (C.thetaRootPerm_weight α).symm
    have hbc (α : Q.C.h.root) : Q.C.rootBase.IsPos (C'.thetaRootPerm α) ↔ Q.C.rootBase.IsPos α := by
      rw [ht α]
      exact C.thetaRootPerm_isPos_iff α
    have «hλp» : C'.IsProjectionFor Q.C.rootBase
        (μ + 2 • D.rho - (fullHalfSumFor (Q := Q') Q.C.rootBase).comp C'.includeCompact) «λ» := by
      have hr : (fullHalfSumFor (Q := Q) Q.C.rootBase).comp C.includeCompact =
          C.rho (fun _ ↦ True) := by
        rw [show fullHalfSumFor (Q := Q) Q.C.rootBase = Q.C.rho from
          signedFullRootWeight_positive_eq_rho (Q := Q), C.rho_comp_includeCompact]
      change C.IsProjectionFor Q.C.rootBase
        (μ + 2 • D.rho - (fullHalfSumFor (Q := Q) Q.C.rootBase).comp C.includeCompact) «λ»
      rw [hr]
      exact ⟨⟨«hλ».2.1.1, fun α hα ↦ «hλ».2.1.2 α trivial hα⟩,
        fun x hx ↦ «hλ».2.2 x ⟨hx.1, fun α _ hα ↦ hx.2 α hα⟩⟩
    letI : Q'.ambientPair.Presentation := ABPTV.leviGroupPresentation Q' C'.levi_isLinearlyReductive
    exact (C'.projectedNorm_le_of_lowest_at_centralizer_hc X hX κ η ν hκ hmin' hν' hq' hzero
      δ μ «λ» hδ hmin.1 Q.C.rootBase hbc
      ⟨«hλ».1.1, fun α hα ↦ «hλ».1.2 α trivial hα⟩ «hλp»).1
  have he : ν = «λ» := by
    by_cases «hλz» : «λ» = 0
    · by_cases hνz : ν = 0
      · exact hνz.trans «hλz».symm
      · have hh := hreverse hνz
        simp only [«hλz», map_zero] at hh
        exact (not_lt_of_ge hh (D.positive ν hνz)).elim
    · by_cases hνz : ν = 0
      · have hh := (hforward «hλz»).1
        simp only [hνz, map_zero] at hh
        exact (not_lt_of_ge hh (D.positive «λ» «hλz»)).elim
      · exact (hforward «hλz»).2 (le_antisymm (hreverse hνz) (hforward «hλz»).1)
  exact ⟨b, hb, hdom, he ▸ hν⟩

end ClassicalFPP.BottomLayerCartan
