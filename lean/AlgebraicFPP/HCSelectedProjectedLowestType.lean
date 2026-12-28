import ClassicalFPP.SelectedProjectedLowestType
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedCompactTypeHom
import AlgebraicFPP.HCSelectedBottomLayerBoundaryGrading
import AlgebraicFPP.HCSelectedLowestTypeCorrespondence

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
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => P.compactLiePair C.ambientPoints
local notation "R" => Q.C.rootSystem
local notation "B₀" => D.weightForm
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)

/-- With full prescribed multiplicity, the ordinary lowest-type
correspondence holds in the selected constituent when the shifted
prescribed weight is orthogonal to the Levi roots. -/
theorem exists_selectedShiftedOccurrence_of_central_shiftedWeight_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (F : ABPTV.BottomLayerSubquotient Q Z X) (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviLowest Z τ ξ) (hμ : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 →
      B₀ (μ + 2 • D.rho) (C.root α) = 0)
    (δ : CompactType A₀) (hδ : D.IsHighestWeight δ μ) (hδocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hfull :
      letI := δ.action
      letI := F.source.coaction
      letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      letI := (Q.rightCohomologicalInduction Q.degree Z).coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.inclusion))) ∧
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.quotient)))) :
    Nonempty (HCSelectedShiftedOccurrence C X Z τ ξ) := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  have hδ' : D.IsHighestWeight δ (ξ + C.noncompactShift) := hμ ▸ hδ
  refine ⟨⟨F, ?_, ?_⟩⟩
  · intro σ ζ hσocc hσ hmin
    have he := C.leviLowest_highestWeight_eq_of_central_shiftedWeight Z hZ lam hχ
      τ σ ξ ζ μ hτ.2.1 hτ.1
      ⟨hσocc, hσ, fun υ ν hv hn ↦ hmin.trans (hτ.2.2 υ ν hv hn)⟩ hμ «hλ».1.1 horth
    subst ζ
    let I := Q.rightCohomologicalInduction Q.degree Z
    letI := σ.action
    letI := Z.coaction
    letI := δ.action
    letI := F.source.coaction
    letI := I.coaction
    letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    obtain ⟨e⟩ := C.exists_ambientMultiplicityEquiv_leviMultiplicity Eₐ.summand Eₐ.internal
      Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial
      Eₗ.trivial_eq Z lam hχ δ σ ξ hδ' hσ hσocc
    let i := postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines F.inclusion))
    let q := postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines F.quotient))
    let e' := e.symm.trans ((LinearEquiv.ofBijective i hfull.1).symm.trans
      (LinearEquiv.ofBijective q hfull.2))
    exact ⟨δ, hδ', hδocc, e'.finrank_eq.le⟩
  · intro δ' η hmin hη
    let T := P.compactTypePairLift C.ambientPoints δ'
    let e : T.V ≃ₗ[ℂ] (Fin δ'.dim → ℂ) := ULift.moduleEquiv
    letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
    obtain ⟨f, hf⟩ := C.exists_selectedCompactTypeHom_hc Z F δ' hmin.1
    obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ' η hη
    have hT := P.compactTypePairLift_irreducible C.ambientPoints δ'
    obtain ⟨hle, heq⟩ := C.rightInduction_cost_le_of_central_shiftedWeight Z hZ lam hχ
      τ ξ μ «λ» hτ.2.1 hτ.1 hμ «hλ» hq horth Q.degree T hT η v hv hcart hpos f hf
    have hu := C.compactType_cost_le_of_isLowest hmin hη hδocc hδ
    exact ⟨τ, ξ, hτ.1, hτ.2.1, (heq (le_antisymm hle hu)).trans hμ⟩

/-- At the parabolic centralizer of the prescribed projected parameter,
reverse comparison of projected norms identifies the two projections.
The prescribed Levi type is only required to occur. -/
theorem selected_projectedParameter_eq_of_reverse_norm_bound_hc
    (Z : Representations.{u} Q.leviPair) {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (F : ABPTV.BottomLayerSubquotient Q Z X) (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (hq : C.ContainsLambdaAParabolic «λ»)
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 → B₀ «λ» (C.root α) = 0)
    (δ : CompactType A₀) (η : C.Weight) (hδ : D.IsHighestWeight δ η)
    (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (b : (R).Base) (hb : ∀ α : Q.C.h.root, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α)
    («λ'» : C.Weight) (hη : C.IsDominantFor b (η + 2 • D.rho))
    («hλ'» : C.IsProjectionFor b
      (η + 2 • D.rho - (fullHalfSumFor (Q := Q) b).comp C.includeCompact) «λ'»)
    (hbound : B₀ «λ'» «λ'» ≤ B₀ «λ» «λ») :
    «λ'» = «λ» ∧ (η C.compactGrading).re = (μ C.compactGrading).re := by
  let T := P.compactTypePairLift C.ambientPoints δ
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨f, hf⟩ := C.exists_selectedCompactTypeHom_hc Z F δ hocc
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ η hδ
  obtain ⟨hle, heq⟩ := C.rightInduction_projectedNorm_le_at_central_parameter
    Z lam hχ τ ξ μ «λ» hτ hτocc hμ «hλ» hq horth Q.degree T
    (P.compactTypePairLift_irreducible C.ambientPoints δ) η v hv hcart hpos f hf b hb «λ'» hη «hλ'»
  exact heq (le_antisymm hbound hle)

/-- In the central-parameter case, an ordinary lowest type whose projected
norm is at most the prescribed projected norm is the determinant shift
of an ordinary lowest inducing type. -/
theorem selected_lowest_inverse_of_central_projectedNorm_bound_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (F : ABPTV.BottomLayerSubquotient Q Z X) (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviLowest Z τ ξ) (hμ : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 → B₀ «λ» (C.root α) = 0)
    (δ₀ δ : CompactType A₀) (η : C.Weight)
    (hδ₀ : D.IsHighestWeight δ₀ μ) (hocc₀ : δ₀.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hδ : D.IsHighestWeight δ η) (hmin : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ)
    (b : (R).Base) (hb : ∀ α : Q.C.h.root, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α)
    («λ'» : C.Weight) (hη : C.IsDominantFor b (η + 2 • D.rho))
    («hλ'» : C.IsProjectionFor b
      (η + 2 • D.rho - (fullHalfSumFor (Q := Q) b).comp C.includeCompact) «λ'»)
    (hbound : B₀ «λ'» «λ'» ≤ B₀ «λ» «λ») :
    ∃ σ ζ, C.IsLeviLowest Z σ ζ ∧ η = ζ + C.noncompactShift := by
  have hgr := (C.selected_projectedParameter_eq_of_reverse_norm_bound_hc Z F lam hχ τ ξ μ «λ»
    hτ.2.1 hτ.1 hμ «hλ» hq horth δ η hδ hmin.1 b hb «λ'» hη «hλ'» hbound).2
  obtain ⟨σ, ζ, hσocc, hσ, hshift⟩ :=
    C.selected_highestWeight_inverse_of_prescribed_grading_bound_hc Eₐ Eₗ Z F lam hχ
      τ ξ hτ.2.1 hτ.1 μ hμ δ η hδ hmin.1 hgr.le
  have hcost := C.compactType_cost_le_of_isLowest hmin hδ hocc₀ hδ₀
  have hdiff := C.shifted_cost_sub_eq_levi_cost_sub Z hZ lam hχ τ σ ξ ζ
    hτ.2.1 hσ hτ.1 hσocc
  rw [← hμ, ← hshift] at hdiff
  have hcost' : C.leviCost ζ ≤ C.leviCost ξ :=
    sub_nonpos.mp (hdiff.symm.trans_le (sub_nonpos.mpr hcost))
  exact ⟨σ, ζ, ⟨hσocc, hσ, fun ν θ hνocc hν ↦ hcost'.trans (hτ.2.2 ν θ hνocc hν)⟩, hshift⟩

end ClassicalFPP.BottomLayerCartan
