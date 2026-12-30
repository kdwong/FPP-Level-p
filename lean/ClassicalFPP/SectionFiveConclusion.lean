import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.SectionFiveQuaternionicHighestRowsAllRanks
import ClassicalFPP.SectionFiveQuaternionicCompactNorm
import ClassicalFPP.RationalLowestExistence
import ClassicalFPP.SectionFiveQuaternionicAbsoluteGap
import ClassicalFPP.SectionFiveQuaternionicSpectrum
import ClassicalFPP.SectionFiveSiegelWitness
import ClassicalFPP.SectionFiveResidualTransfer
import ClassicalFPP.SectionFiveQuaternionicResidualSelectedFamily
import ClassicalFPP.SectionFiveQuaternionicSelectedSigns
import ClassicalFPP.SectionFourReversalTransport
import ClassicalFPP.SectionFiveTailOrder

/-! The conclusion of Section 5 for the original quaternionic Cartan pair. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

private theorem segment_coordinates {A B g ι : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Fintype ι] [DecidableEq ι]
    [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]
    {X : HC.{0} ρP.pair} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (Z : ABPTV.SelectedCohomologicalDatum Q X)
    (C : PositiveCartan (ℂ ⊗[ℝ] g)) (e : Q.C = C)
    (b : Module.Basis ι ℂ (Module.Dual ℂ C.h))
    (hr : Set.range C.rootSystem.root = symplecticCoordinateRoots b) (a : ι)
    (c v : ι → ℝ) (t : ℝ)
    (hg : ∀ i, b i (e ▸ Q.grading : C.h) = if t ≤ c i then 1 else 0)
    (hv : ∀ i, (b.repr (e ▸ (Z.parameter + Q.rhoU) : Module.Dual ℂ C.h) i).re = v i) :
    ∃ E : ClassicalSegmentCoordinates Q Z.parameter ι,
      (∀ i, i ∈ E.segment ↔ t ≤ c i) ∧
      ∀ i, (E.basis.repr (Z.parameter + Q.rhoU) i).re = v i := by
  subst C
  let R := Q.C.rootSystem
  refine ⟨⟨normalizedSymplecticInvariantForm R R.toInvariantForm b hr a, b, 1, one_ne_zero,
    ?_, {i | t ≤ c i}, hg, ?_⟩, fun _ ↦ Iff.rfl, hv⟩
  · intro i j
    rw [normalizedSymplecticInvariantForm_apply]
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  · exact fun β ↦ symplecticCoordinateRoot_isClassical b (hr ▸ ⟨β, rfl⟩)

/-- The squared shifted norm of a highest weight is a sum of squares of natural sites.
Its least value gives a lowest type with two dominant rows. -/
theorem exists_lowest_rows {p q : ℕ}
    (X : HC.{0} (quaternionicSymplecticPresentation p q).pair) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible) :
    ∃ (α : Weight p) (β : Weight q) (μ : CompactType K[p,q]), Antitone α ∧ Antitone β ∧
      (D[p,q]).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ ∧
      (D[p,q]).IsHighestWeight μ (originalQuaternionicRowWeight p q α β) := by
  classical
  let _ : Nontrivial X.obj.V := hX.1
  obtain ⟨μ, hμ⟩ := exists_lowest_rational_compact_type (D[p,q]) (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction (by
    intro r
    refine ((Set.finite_Iic ⌊r⌋₊).image (Nat.cast : ℕ → ℝ)).subset ?_
    rintro _ ⟨⟨⟨τ, ψ⟩, ⟨_, hw⟩, rfl⟩, hr⟩
    obtain ⟨α, β, _, _, rfl⟩ := originalQuaternionicCompact_highest_rows_all_ranks p q τ ψ hw
    have he : (((sites α β).map (fun i ↦ i ^ 2)).sum : ℕ) =
        (D[p,q]).cost (originalQuaternionicRowWeight p q α β) := by
      simp [originalQuaternionicRowWeight_cost_sites, Nat.cast_multiset_sum, Multiset.map_map]
    exact ⟨_, Nat.le_floor (he.trans_le hr), he⟩)
  obtain ⟨ψ, hw⟩ := (D[p,q]).exists_highestWeight μ
  obtain ⟨α, β, hα, hβ, rfl⟩ := originalQuaternionicCompact_highest_rows_all_ranks p q μ ψ hw
  exact ⟨α, β, μ, hα, hβ, hμ, hw⟩

/-- The two changes in the second row of Proposition 5.3. -/
def DetectingChange {s : ℕ} (lam : Weight s) (σ : Fin s ⊕ Fin s) : Prop :=
  (∃ R, σ = .inr R ∧ lam R = 1 ∧ ∀ j, R < j → lam j ≠ 1) ∨
  (∃ R, σ = .inl R ∧ lam R = 0 ∧ ∀ j, j < R → lam j ≠ 0)

def detectingWeight {s : ℕ} (m : ℕ) (lam : Weight s) (hs : 0 < s) (σ : Fin s ⊕ Fin s) :=
  originalQuaternionicCompactWeightEquiv (s + m) s
    (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
     minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ)

/-- The part of Proposition 5.3 used here. The signs belong to the
irreducible constituent containing the prescribed lowest type. -/
def ResidualDeformationStatement (s m : ℕ) (lam : Weight s) : Prop :=
  Antitone lam → ∀ (F : QuaternionicDeformationParameters s m lam) (hs : 0 < s)
    (δ : CompactType K[s + m,s]),
    (D[s + m,s]).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam) →
    (∀ x : Fin s → ℝ,
      letI := δ.action
      let S := quaternionicResidualOrdinaryStandardModule s m lam x
      letI := S.coaction
      (D[s + m,s]).IsLowest S.coaction δ ∧
        Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] K[s + m,s]) (Fin δ.dim → ℂ) S.V) = 1) →
    ∃ (σ : Fin s ⊕ Fin s) (τ : CompactType K[s + m,s]),
      DetectingChange lam σ ∧ (D[s + m,s]).IsHighestWeight τ (detectingWeight m lam hs σ) ∧
      (D[s + m,s]).IsNeighbor δ τ ∧
      Nonempty (QuaternionicSelectedDeformation s m lam F δ τ)

open CategoryTheory ClassicalFPP.RationalComodule in
private theorem admissible_of_iso {A l : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing l] [LieAlgebra ℂ l] {R : GKCoordinates (ℂ ⊗[ℝ] A) l} [R.Presentation]
    {J L : Representations.{0} R} (e : J ≅ L) (h : HasFiniteMultiplicities J.coaction) :
    HasFiniteMultiplicities L.coaction := by
  let _ := J.coaction
  let _ := L.coaction
  intro n τ hτ
  let _ := τ
  let _ : Module.Finite ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin n → ℂ) J.V) := h n τ hτ
  let f := Representations.toComoduleHom (Representations.morphism_intertwines e.hom)
  let g := Representations.toComoduleHom (Representations.morphism_intertwines e.inv)
  refine Module.Finite.of_surjective (postcompose (U := Fin n → ℂ) f) ?_
  intro a
  exact ⟨g.comp a, TauCeti.Comodule.Hom.ext fun u ↦
    LinearMap.congr_fun (congrArg Representations.linearMap e.inv_hom_id) (a u)⟩

/-- Uniqueness of the constituent carrying δ identifies the selected
member of the ray at zero with the residual factor of the given module. -/
theorem selected_residual_signs {s m : ℕ} {lam : Weight s}
    {F : QuaternionicDeformationParameters s m lam} {δ τ : CompactType K[s + m,s]}
    (W : QuaternionicSelectedDeformation s m lam F δ τ)
    (J : Representations.{0} (P[s + m,s]).pairCoordinates) (hJ : J.IsIrreducible)
    (hsub : ∃ a, Representations.IsSubquotient J
      (quaternionicChamberStandardModule s m lam (F.exponentsAt 0) a))
    (hocc : δ.Occurs J.coaction) :
    HasFiniteMultiplicities J.coaction ∧ ResidualSigns (quaternionicRealStructure (s + m) s) J δ τ := by
  obtain ⟨a, ha⟩ := hsub
  obtain ⟨e⟩ := W.selected_unique_chamber ⟨0, by simp⟩ a J hJ ha hocc
  obtain ⟨hsep, hreal⟩ := quaternionicCompactPair_real_points (s + m) s
  obtain ⟨G, _, _, ⟨u, hu⟩, ⟨v, hv⟩⟩ := quaternionicSelectedFamily_rationalSigns W.toSelectedCompactFamily
    (quaternionicRealStructure (s + m) s) hsep hreal (fun _ ↦ rfl)
  exact ⟨admissible_of_iso e (W.selected_admissible _), G.pullback e.inv,
    (leviType_opposite_signs_pairIso_iff e.symm G
      ⟨δ.dim, δ.action, δ.simple⟩ ⟨τ.dim, τ.action, τ.simple⟩).mpr
      ⟨u, v, mul_neg_of_pos_of_neg hu hv⟩⟩

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
  {u w : ℕ} {γ : Weight u} {η : Weight w} (o : TailOrder α β γ η)

local notation "c" => quaternionicContentCoordinates α β
local notation "C" => quaternionicContentCompatiblePositiveCartan α β hα hβ
local notation "ε₀" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε₀" => signaturePlaneSign_square (Fin p) (Fin q)

/-- Induction in stages identifies the shifted infinitesimal character
of a proper coarsening in the original Cartan coordinates. -/
def QuaternionicStages (v₀ : Fin p ⊕ Fin q → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    let d := fun i ↦ if t ≤ (c) i then (1 : ℝ) else 0
    quaternionicGradedParabolic ε₀ hε₀ d ≠ ⊤ →
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
      (Q : ProperThetaStableParabolic (P[p,q]) B) (T : Q.ambientPair.Presentation),
      letI := T
      ∃ (Z : ABPTV.SelectedCohomologicalDatum Q X)
      (e : Q.C = (C)), (e ▸ Q.grading : (C).h) = quaternionicFullCartanParameter ε₀ hε₀ d ∧
      ∀ i, ((originalQuaternionicFullWeightBasis p q).repr
        (e ▸ (Z.parameter + Q.rhoU) : Module.Dual ℂ (C).h) i).re = v₀ i

/-- The double root at any marked coordinate proves properness. -/
theorem selected_segments {v₀ : Fin p ⊕ Fin q → ℝ}
    (hst : QuaternionicStages α β hα hβ X v₀) : SelectedSegments X (c) v₀ := by
  rintro t hpos ⟨i, hi⟩
  let d := fun j ↦ if t ≤ (c) j then (1 : ℝ) else 0
  have hp := quaternionicGradedParabolic_proper_of_coordinate ε₀ hε₀ d i (by simp [d, hi])
  obtain ⟨B, _, _, Q, T, Z, e, hg, hv⟩ := hst t hpos hp
  letI := T
  refine ⟨B, _, _, Q, T, Z, segment_coordinates Z (C) e (originalQuaternionicFullWeightBasis p q)
    (originalQuaternionicFull_rootSystem_range p q) i (c) v₀ t ?_ hv⟩
  intro j
  exact (congrArg (fun H ↦ (originalQuaternionicFullWeightBasis p q) j H) hg).trans
    ((originalQuaternionicFullWeightBasis_parameter p q d j).trans (by
      by_cases h : t ≤ (c) j <;> simp [d, h]))

local notation "ho" => o.bounds hα hβ
local notation "a" => zeroLength γ
local notation "s" => retainedRank η (a)
local notation "m" => (a) - (s)
local notation "ht" => (retainedRank_bounds (ho).2.1 (ho).2.2).2.2
local notation "lam" => tailWeight η (ht)
local notation "ω" => originalQuaternionicRowWeight p q α β

/-- The residual member of the inducing datum, with the indicated compact
types in the product of the residual and exterior factors. -/
def HasRetainedFactor (x : Fin (s) → ℝ) : Prop :=
  ∀ δ : CompactType K[(s) + (m),s],
    (D[(s) + (m),s]).IsHighestWeight δ
      (originalQuaternionicRowWeight ((s) + (m)) (s) 0 (lam)) →
    ∃ J : Representations.{0} (P[(s) + (m),s]).pairCoordinates, J.IsIrreducible ∧
      (∃ chamber, Representations.IsSubquotient J (quaternionicChamberStandardModule (s) (m) (lam) x chamber)) ∧
      δ.Occurs J.coaction ∧
      ∀ (hs : 0 < (s)) (σ : Fin (s) ⊕ Fin (s)) (τ : CompactType K[(s) + (m),s]),
        DetectingChange (lam) σ →
        (D[(s) + (m),s]).IsHighestWeight τ (detectingWeight (m) (lam) hs σ) →
        (D[(s) + (m),s]).IsNeighbor δ τ →
        let d := o.shifts
          (.inl (tailIndex (zeroLength_le γ)
            ⟨0, hs.trans_le (retainedRank_bounds (ho).2.1 (ho).2.2).2.1⟩))
          (Sum.map (tailIndex (ht)) (tailIndex (ht)) σ)
        ResidualPosition (D[p,q]) X μ (ω) (originalQuaternionicSignedShift p q d.1 d.2)
          h23 (quaternionicRealStructure ((s) + (m)) (s)) J δ τ

include hα hβ hμ in
private theorem signed_neighbor {i : Fin p ⊕ Fin p} {j : Fin q ⊕ Fin q}
    (hi : TailOrder.Admissible α i) (hj : TailOrder.Admissible β j) :
    ∃ θ, (D[p,q]).IsHighestWeight θ ((ω) + originalQuaternionicSignedShift p q i j) ∧
      (D[p,q]).IsNeighbor μ θ := by
  rw [originalQuaternionicRowWeight_add_signedShift]
  cases p with
  | zero => exact isEmptyElim i
  | succ p =>
    cases q with
    | zero => exact isEmptyElim j
    | succ q => exact originalQuaternionic_signed_highest_neighbor p q μ α β hα hβ hμ i j hi hj

include hlow hμ in
/-- Proposition 5.2 supplies a single lowest type for the whole ray.
The two signs in Proposition 5.3 pass to the actual first level. -/
theorem retained_first_level
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X) (hH : H.Nondegenerate)
    (h53 : ResidualDeformationStatement (s) (m) (lam))
    (F : QuaternionicDeformationParameters (s) (m) (lam))
    (hfactor : HasRetainedFactor α β hα hβ X μ h23 o (F.exponentsAt 0)) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation p q) (D[p,q]) X) := by
  obtain ⟨_, _, hlam, _, _, _, _, _, δ, hδ, hmult⟩ :=
    original_proposition52 γ η (ho).1 (ho).2.1 (ho).2.2
  obtain ⟨i, _⟩ := F.moving_nonempty
  have hs : 0 < (s) := Nat.zero_lt_of_lt i.isLt
  obtain ⟨σ, τ, hc, hw, hn, ⟨W⟩⟩ := h53 hlam F hs δ hδ hmult
  obtain ⟨J, hJ, hsub, hocc, hplace⟩ := hfactor δ hδ
  obtain ⟨hadm, hsign⟩ := selected_residual_signs W J hJ hsub hocc
  have hb := retainedRank_bounds (ho).2.1 (ho).2.2
  have hl := quaternionic_zero_tail_first_box_admissible γ (ho).1 (hs.trans_le hb.2.1)
  have hr := quaternionic_tail_detecting_shift_admissible η (ho).2.1 (ht) hb.1 σ hc
  obtain ⟨h₁, h₂⟩ := o.admissible hl.2.2 hr
  exact (hplace hs σ τ hc hw hn).indefinite H hH hlow hJ hadm
    (quaternionicCompactRealization _ _) hsign
    (fun cartan ↦ originalQuaternionicSignedWeight_compactDominant p q cartan α β _ _ h₁ h₂)
    (signed_neighbor α β hα hβ μ hμ h₁ h₂)

variable (i₀ : Fin p ⊕ Fin q)
local notation "I" => quaternionicContentBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
local notation "v" => selectedCoordinates (I) h23 (originalQuaternionicFullWeightBasis p q)
local notation "r" => fun i ↦ o.second (tailIndex (ht) i)
local notation "E" => content (sites γ η) ''
  {z | z ∈ prefixSites γ (a) + prefixSites η (s)}

/-- Conclusion of Section 5 for either order of the two compact rows.
The inducing identifications concern the selected parameter before the
gap and the moving set are chosen. -/
theorem sectionFiveConclusion
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X) (hH : H.Nondegenerate)
    (hgood : ABPTV.GoodRangeSimple (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q))
    (hdata : ∃ (x : Fin (s) → ℝ) (S : QuaternionicSpectrum (c) (v) (r) (E) x),
      S.MatchesUnpaired γ η (ho).2.1 (ho).2.2 ∧
      (∀ j, SiegelComparison α β hα hβ i₀ X μ hX hlow hμ h23 (S.chain j)) ∧
      QuaternionicStages α β hα hβ X (v) ∧ HasRetainedFactor α β hα hβ X μ h23 o x)
    (Λ : (C).DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hno : ¬ ABPTV.HasProperWeaklyGood (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q) X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation p q) (D[p,q]) X) := by
  obtain ⟨_, ℓ, h, gap⟩ :=
    selected_absolute_gap (I) h23 (originalQuaternionicFullWeightBasis p q)
      (originalQuaternionicFull_rootSystem_range p q) i₀ Λ hχ hout
  obtain ⟨x, S, hfixed, hcmp, hseg, hfactor⟩ := hdata
  by_contra hdef
  have hunit := fun j ↦ excludes_large_of_comparison α β hα hβ i₀ X μ hX hlow hμ h23
    H hH hdef (hcmp j)
  have hex : ∀ z ∈ (E), 1 < z := by
    rintro _ ⟨B, hB, rfl⟩
    exact original_exterior_content_gt_one (ho).1 (ho).2.1 (ho).2.2 hB
  obtain ⟨F, hF, _⟩ := S.deformation (k := lam)
    (fun j ↦ (o.second_content _).trans (retained_content (ho).1 (ho).2.1 (ho).2.2 j))
    hex gap hunit (S.fixed_coordinates (ho).1 (ho).2.1 (ho).2.2 hfixed)
    (retained_weight_bound (ho).2.1 (ho).2.2).2
    (no_separated_segment (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q) X hX hno hgood (selected_segments α β hα hβ X hseg) gap)
  exact hdef (retained_first_level α β hα hβ X μ hlow hμ h23 o H hH
    (quaternionicResidualSelectedFamily (hQuaternionicKS := hQuaternionicKS) _ _ _) F (by rw [hF]; exact hfactor))

end ClassicalFPP.SectionFive
