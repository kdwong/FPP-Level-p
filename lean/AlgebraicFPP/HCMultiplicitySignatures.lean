import AlgebraicFPP.HCMultiplicityBound
import AlgebraicFPP.HCConnectedBottomLayerFormNormalization
import AlgebraicFPP.HCSelectedSourceFormComparison

/-! One normalization on all bottom-layer multiplicity spaces. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV.CorrespondingLeviDatum

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
  {X : Langlands.HarishChandra.HC.{u} ρX.pair} {μ a : C.Weight}
  (Z : CorrespondingLeviDatum C X μ a)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "Y" => inCoordinates (P := P.pairCoordinates) ρX X
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)
local notation "I" => Z.realization.bottomLayerImage C.ambientPoints C.leviPoints
local notation "γ" => P.pairCoordinatesConjugation C.realAdjoint

/-- The comparison on all matched multiplicity spaces for two fixed forms. -/
def HasMultiplicityPairing (b : Z.inducing.V →ₗ⋆[ℂ] Z.inducing.V →ₗ[ℂ] ℂ)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
    C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
    ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
      MultiplicityTransfer (typeEvaluation τ.action Z.inducing.coaction)
        (typeEvaluation σ.action (Y).coaction) b H (I) ∧
        ∃ n, IsMultiplicityForm (typeEvaluation σ.action (Y).coaction) H n

variable (Eₐ : FiniteCoalgebraDecomposition (ℂ ⊗[ℝ] A₀)) (Eₗ : FiniteCoalgebraDecomposition B)
    (δ : CompactType A₀) (hX : (inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hlow : D.IsLowest (inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a)
    (hselect : ∀ U : Representations.{u} P.pairCoordinates, U.IsIrreducible →
      Representations.IsSubquotient U (Q.rightCohomologicalInduction Q.degree Z.inducing) →
      δ.Occurs U.coaction → Nonempty (X.obj ≅ U))
    (b : Z.LeviForm) (hb : b.toForm.Nondegenerate)

include Eₐ Eₗ δ hX hlow hδ «hλ» hq hselect hb in
/-- The coefficient comparison gives a single choice of the ambient form
before the compact type or the shift is chosen. -/
theorem exists_multiplicity_pairing :
    ∃ H : (Y).InvariantHermitianForm (γ),
      H.toForm.Nondegenerate ∧ Z.HasMultiplicityPairing b.toForm H.toForm := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite Q.ambient_preservesBracket
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactOppositeParabolicPair_preservesBracket C.ambientPoints C.leviPoints)
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactLieAtLeviGroup_preservesBracket C.ambientPoints)
  obtain ⟨φ⟩ := Q.compactOppositeDeterminantScalarEquiv_nonempty C.ambientPoints C.leviPoints
  have hdom : C.compactDominant (Z.lowestWeight + C.noncompactShift) := by
    rw [← Z.weight_shift]
    let T := P.compactTypePairLift C.ambientPoints δ
    letI : FiniteDimensional ℂ T.V := Module.Finite.equiv ULift.moduleEquiv.symm
    obtain ⟨v, hv, hw, hp⟩ := P.compactTypePairLift_highest C.ambientPoints D δ μ hδ
    exact ⟨C.isRealWeight_of_isLambdaA «hλ», C.compactHighest_coroot_nonneg T.action μ hv hw hp⟩
  have hδ' : D.IsHighestWeight δ (Z.lowestWeight + C.noncompactShift) := Z.weight_shift ▸ hδ
  have hδocc := C.exists_compactLiftHom_of_occurs δ (Y) hlow.1
  have hfull (τ : LeviCompactType B) (ξ : C.Weight) (σ : CompactType A₀)
      (ho : τ.Occurs Z.inducing.coaction) (ht : C.IsLeviHighestWeight τ ξ)
      (hd : C.compactDominant (ξ + C.noncompactShift))
      (hw : D.IsHighestWeight σ (ξ + C.noncompactShift)) :
      Function.Surjective (fun j : P.compactTypePairLift C.ambientPoints σ ⟶
        (R).obj Z.realization.source ↦ j ≫ (R).map Z.realization.inclusion) ∧
      Function.Bijective (fun j : P.compactTypePairLift C.ambientPoints σ ⟶
        (R).obj Z.realization.source ↦ j ≫ (R).map Z.realization.quotient) := by
    have hle := Z.multiplicity_le_of_selected Eₐ Eₗ δ hX hlow hδ «hλ» hq hselect
      hdom b hb τ ξ σ ho ht hd hw
    obtain ⟨hi, hp⟩ := Z.shifted_multiplicity_bijective_of_finrank_le_hc Eₐ Eₗ
      τ ξ σ ht ho hw hle
    exact ⟨(C.compactLift_postcompose_bijective σ Z.realization.inclusion hi).surjective,
      C.compactLift_postcompose_bijective σ Z.realization.quotient hp⟩
  obtain ⟨H, hH, hpair⟩ := Q.exists_simultaneous_selectedQuotient_calibrated_lifts_hc
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite C.ambientPoints C.leviPoints
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq Z.inducing C.realAdjoint b φ C X hX
    Z.realization Z.parameter Z.character hb
    ⟨Z.lowestType, Z.lowestWeight, δ, Z.lowest.1, Z.lowest.2.1, hdom, hδ', hδocc⟩ hfull
  refine ⟨H, hH, ?_⟩
  intro τ Δ ho ht hd σ hw
  have he : (Z.lowestWeight + Δ) + C.noncompactShift = μ + Δ :=
    (add_right_comm _ _ _).trans (congrArg (· + Δ) Z.weight_shift.symm)
  rw [← he] at hd hw
  exact (hpair τ _ σ ho ht hd hw).2 (hfull τ _ σ ho ht hd hw).1

include Eₐ Eₗ δ hX hlow hδ «hλ» hq hselect hb in
/-- The scalar relating the prescribed ambient form to the comparison form
is real and nonzero. Multiplying the inducing form by the same scalar therefore
fixes the normalization simultaneously for all shifts. -/
theorem normalize_multiplicity_pairing
    (H : ABPTV.InvariantHermitianForm (P := P) ρX X) (hH : H.Nondegenerate) :
    ∃ c : ℝ, c ≠ 0 ∧ Z.HasMultiplicityPairing ((c : ℂ) • b.toForm) H.toForm := by
  letI := Eₐ.decidable
  obtain ⟨F₀, hF₀, ht⟩ :=
    Z.exists_multiplicity_pairing Eₐ Eₗ δ hX hlow hδ «hλ» hq hselect b hb
  have hne : H.toForm ≠ 0 := by
    letI : Nontrivial X.obj.V := hX.1
    obtain ⟨x, hx⟩ := exists_ne (0 : X.obj.V)
    intro he
    apply hx
    apply hH.1 x
    intro y
    exact LinearMap.congr_fun (LinearMap.congr_fun he x) y
  let F := H.toPairForm_of_connected X C.realAdjoint C.ambientPoints C.ambientConnected
  obtain ⟨c, hc, he⟩ := ABPTV.pair_forms_scalar_of_finiteMultiplicity X (γ)
    C.ambientPoints P.preservesBracket Eₐ.summand Eₐ.internal Eₐ.finite Eₐ.trivial Eₐ.trivial_eq
    hX F₀ F hF₀ hne
  change H.toForm = (c : ℂ) • F₀.toForm at he
  refine ⟨c, hc, ?_⟩
  rw [he]
  intro τ Δ ho hw hd σ hσ
  obtain ⟨htau, n, hn⟩ := ht τ Δ ho hw hd σ hσ
  exact ⟨htau.smul _, _, hn.smul _⟩

end ClassicalFPP.ABPTV.CorrespondingLeviDatum
