import ClassicalFPP.TranslatedLowestSubquotient
import ClassicalFPP.SelectedLowestTypeCorrespondence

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

/-- If the shifted compact highest weight is orthogonal to the Levi
roots, the ordinary lowest-type norm has its minimum at the prescribed
weight. Equality forces equality of the compact highest weights. -/
theorem rightInduction_cost_le_of_central_shiftedWeight
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (hq : C.ContainsLambdaAParabolic «λ»)
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 →
      B₀ (μ + 2 • D.rho) (C.root α) = 0)
    (n : ℕ) (T : GKModule.{u} K) [FiniteDimensional ℂ T.V] (hT : T.IsIrreducible)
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
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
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

/-- With full prescribed multiplicity, the ordinary lowest-type
correspondence holds in the selected constituent when the shifted
prescribed weight is orthogonal to the Levi roots. -/
theorem exists_selectedShiftedOccurrence_of_central_shiftedWeight
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible) (X : HarishChandraAction P V)
    (F : BottomLayerSubquotient Q Z X) (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviLowest Z τ ξ) (hμ : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 →
      B₀ (μ + 2 • D.rho) (C.root α) = 0)
    (δ : CompactType A₀) (hδ : D.IsHighestWeight δ μ) (hδocc : δ.Occurs X.compactAction)
    (hfull :
      letI := δ.action
      letI := F.source.coaction
      letI := X.compactAction
      letI := (Q.rightCohomologicalInduction Q.degree Z).coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.inclusion))) ∧
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.quotient)))) :
    Nonempty (SelectedShiftedOccurrence C X Z τ ξ) := by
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
    letI := X.compactAction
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
    obtain ⟨f, hf⟩ := C.exists_selectedCompactTypeHom Z F δ' hmin.1
    obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ' η hη
    have hT := P.compactTypePairLift_irreducible C.ambientPoints δ'
    obtain ⟨hle, heq⟩ := C.rightInduction_cost_le_of_central_shiftedWeight Z hZ lam hχ
      τ ξ μ «λ» hτ.2.1 hτ.1 hμ «hλ» hq horth Q.degree T hT η v hv hcart hpos f hf
    have hu := C.compactType_cost_le_of_isLowest hmin hη hδocc hδ
    exact ⟨τ, ξ, hτ.1, hτ.2.1, (heq (le_antisymm hle hu)).trans hμ⟩

/-- At the parabolic centralizer of the prescribed projected parameter,
reverse comparison of projected norms identifies the two projections.
The prescribed Levi type is only required to occur. -/
theorem selected_projectedParameter_eq_of_reverse_norm_bound
    (Z : GKModule.{u} Q.leviPair) {X : HarishChandraAction P V}
    (F : BottomLayerSubquotient Q Z X) (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (hq : C.ContainsLambdaAParabolic «λ»)
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 → B₀ «λ» (C.root α) = 0)
    (δ : CompactType A₀) (η : C.Weight) (hδ : D.IsHighestWeight δ η)
    (hocc : δ.Occurs X.compactAction)
    (b : (R).Base) (hb : ∀ α : Q.C.h.root, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α)
    («λ'» : C.Weight) (hη : C.IsDominantFor b (η + 2 • D.rho))
    («hλ'» : C.IsProjectionFor b
      (η + 2 • D.rho - (fullHalfSumFor (Q := Q) b).comp C.includeCompact) «λ'»)
    (hbound : B₀ «λ'» «λ'» ≤ B₀ «λ» «λ») :
    «λ'» = «λ» ∧ (η C.compactGrading).re = (μ C.compactGrading).re := by
  let T := P.compactTypePairLift C.ambientPoints δ
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨f, hf⟩ := C.exists_selectedCompactTypeHom Z F δ hocc
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ η hδ
  obtain ⟨hle, heq⟩ := C.rightInduction_projectedNorm_le_at_central_parameter
    Z lam hχ τ ξ μ «λ» hτ hτocc hμ «hλ» hq horth Q.degree T
    (P.compactTypePairLift_irreducible C.ambientPoints δ) η v hv hcart hpos f hf b hb «λ'» hη «hλ'»
  exact heq (le_antisymm hbound hle)

/-- In the central-parameter case, an ordinary lowest type whose projected
norm is at most the prescribed projected norm is the determinant shift
of an ordinary lowest inducing type. -/
theorem selected_lowest_inverse_of_central_projectedNorm_bound
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible) {X : HarishChandraAction P V}
    (F : BottomLayerSubquotient Q Z X) (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviLowest Z τ ξ) (hμ : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 → B₀ «λ» (C.root α) = 0)
    (δ₀ δ : CompactType A₀) (η : C.Weight)
    (hδ₀ : D.IsHighestWeight δ₀ μ) (hocc₀ : δ₀.Occurs X.compactAction)
    (hδ : D.IsHighestWeight δ η) (hmin : D.IsLowest X.compactAction δ)
    (b : (R).Base) (hb : ∀ α : Q.C.h.root, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α)
    («λ'» : C.Weight) (hη : C.IsDominantFor b (η + 2 • D.rho))
    («hλ'» : C.IsProjectionFor b
      (η + 2 • D.rho - (fullHalfSumFor (Q := Q) b).comp C.includeCompact) «λ'»)
    (hbound : B₀ «λ'» «λ'» ≤ B₀ «λ» «λ») :
    ∃ σ ζ, C.IsLeviLowest Z σ ζ ∧ η = ζ + C.noncompactShift := by
  have hgr := (C.selected_projectedParameter_eq_of_reverse_norm_bound Z F lam hχ τ ξ μ «λ»
    hτ.2.1 hτ.1 hμ «hλ» hq horth δ η hδ hmin.1 b hb «λ'» hη «hλ'» hbound).2
  obtain ⟨σ, ζ, hσocc, hσ, hshift⟩ :=
    C.selected_highestWeight_inverse_of_prescribed_grading_bound Eₐ Eₗ Z F lam hχ
      τ ξ hτ.2.1 hτ.1 μ hμ δ η hδ hmin.1 hgr.le
  have hcost := C.compactType_cost_le_of_isLowest hmin hδ hocc₀ hδ₀
  have hdiff := C.shifted_cost_sub_eq_levi_cost_sub Z hZ lam hχ τ σ ξ ζ
    hτ.2.1 hσ hτ.1 hσocc
  rw [← hμ, ← hshift] at hdiff
  have hcost' : C.leviCost ζ ≤ C.leviCost ξ :=
    sub_nonpos.mp (hdiff.symm.trans_le (sub_nonpos.mpr hcost))
  exact ⟨σ, ζ, ⟨hσocc, hσ, fun ν θ hνocc hν ↦ hcost'.trans (hτ.2.2 ν θ hνocc hν)⟩, hshift⟩

end ClassicalFPP.BottomLayerCartan
