import ClassicalFPP.ExternalQuaternionicParameters
import ClassicalFPP.SectionFiveTailAxes
import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput

/-! The retained factor and its two changes of compact weight. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 1250000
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

local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : HarishChandraAction (originalQuaternionicSymplecticCartanPair p q) V)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : X.IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest X.compactAction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
  {u w : ℕ} {γ : Weight u} {η : Weight w} (o : TailOrder α β γ η)

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation TauCeti.GeneralLinear.coordinateHopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem in_original_chamber {s m} {k : Weight s} {x : Fin s → ℝ}
    {J : GKModule.{0} (P[s + m,s]).pairCoordinates} (irr : J.IsIrreducible)
    (sub : ∃ a, GKModule.IsSubquotient J (quaternionicChamberStandardModule s m k x a)) :
    GKModule.IsSubquotient J (quaternionicResidualOrdinaryStandardModule s m k x) := by
  obtain ⟨a, ha⟩ := sub
  have assoc := (quaternionicOrdinary_normalized_knappStein_family s m k
    (fun _ : Unit ↦ x)).choose_spec.2.2.2.2.2.1.2
  have hx : quaternionicChamberExponents (quaternionicIdentityChamber s) x = x := by
    funext i
    simp [quaternionicIdentityChamber, quaternionicChamberExponents]
  have h := (assoc () a (quaternionicIdentityChamber s) J irr).mp ha
  change GKModule.IsSubquotient J (quaternionicResidualOrdinaryStandardModule s m k
    (quaternionicChamberExponents (quaternionicIdentityChamber s) x)) at h
  rwa [hx] at h

local notation "ho" => o.bounds hα hβ
local notation "a" => zeroLength γ
local notation "s" => retainedRank η (a)
local notation "m" => (a) - (s)
local notation "ht" => (retainedRank_bounds (ho).2.1 (ho).2.2).2.2
local notation "lam" => tailWeight η (ht)
local notation "c" => quaternionicContentCoordinates α β

include hX hlow hμ in
/-- The original rows determine the line degrees and the unmatched
compact string. The inducing constituent is selected before either
of the two changes in Proposition 5.3 is specified. -/
theorem retained_parameters {R : QuaternionicParameterRelation}
    (hzero : ZeroFactorStatement R) (hord : OrdinaryCorrespondenceStatement R)
    {f : CartanData} (hf : R p q X.toGKModule f) (rows : f.Rows (c))
    {v : Fin p ⊕ Fin q → ℝ} (spec : f.Spectrum (c) v) {ℓ h : ℝ}
    (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)
    (bound : f.Boundary ℓ h) (hit : f.SmallCrossing h) :
    ∃ F : QuaternionicDeformationParameters (s) (m) (lam),
      HasRetainedFactor α β hα hβ X μ h23 o (F.exponentsAt 0) := by
  let S := retainedSet γ η
  have hb := retainedRank_bounds (ho).2.1 (ho).2.2
  have eq : (s) + (m) = (a) := Nat.add_sub_of_le hb.2.1
  have ha := eq.le.trans (zeroLength_le γ)
  obtain ⟨x, hx⟩ := retained_lines (ho).1 (ho).2.1 (ho).2.2 (o.rows rows)
  have lines : ((f.restrict S).orient o.swapped).Lines (lam) (m) x := by
    rw [show (f.restrict S).orient o.swapped = (f.orient o.swapped).restrict S by
      cases o.swapped <;> rfl]
    exact hx
  obtain ⟨F, hF, _⟩ := CartanData.moving_lines
    (fun _ ↦ small_mem_retainedSet (ho).1 (ho).2.1 (ho).2.2) lines
    (retained_weight_bound (ho).2.1 (ho).2.2).2 spec gap bound hit
  obtain ⟨J, hJ, param, factor⟩ := hzero X μ _ hX hlow hμ hf rows
    (quaternionicContentCoordinates_pos hα hβ) (quaternionicContentCoordinates_antitone_left hα hβ)
    (quaternionicContentCoordinates_antitone_right hα hβ) h23 S (retainedSet_lower γ η)
    o.swapped (o.axes ha (ht)) (o.ordered ha (ht))
    (o.axes_range (ho).1 (ho).2.1 (ho).2.2 ha (ht) eq rfl)
  have sub := hord param lines.1 lines.2.1 (lam) x
    (hF ▸ F.exponentsAt_nonnegative (le_refl 0)) lines.2.2
  have base := o.base ha (ht)
  have hz : tailWeight γ ha = 0 := by
    funext j
    exact (zero_iff_tail (ho).1 _).mpr (by dsimp [tailIndex]; omega)
  rw [hz] at base
  refine ⟨F, ?_⟩
  rw [hF]
  intro δ hδ
  obtain ⟨occ, pos⟩ := factor.positions hlow hμ hδ base
  refine ⟨J, hJ, in_original_chamber hJ sub, occ, ?_⟩
  intro hs σ τ _ hw _
  let i : Fin ((s) + (m)) := ⟨0, by omega⟩
  have changes := o.change ha (ht) (.inl i) σ
  have first : tailIndex ha i = tailIndex (zeroLength_le γ) ⟨0, hs.trans_le hb.2.1⟩ :=
    Fin.ext (by dsimp [tailIndex, i]; omega)
  simp only [Sum.map_inl, first] at changes
  refine pos τ _ _ hw ?_ changes.2
  intro k
  have ed := originalQuaternionicRowWeight_add_signedShift ((s) + (m)) (s) 0 (lam) (.inl i) σ
  simp only [Pi.zero_apply, Nat.cast_zero, minusculeRowWeight, zero_smul, Finset.sum_const_zero,
    zero_add] at ed
  exact (congrArg₂ (· + ·) (base k) (changes.1 k)).trans (DFunLike.congr_fun ed _)

end ClassicalFPP.SectionFive
