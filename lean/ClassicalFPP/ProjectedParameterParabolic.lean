import ClassicalFPP.RationalVectorStabilizerHopf
import ClassicalFPP.HopfReducednessCharacteristicZero
import ClassicalFPP.RationalStabilizerTangent
import ClassicalFPP.FixedCartanRootSubcomodule
import ClassicalFPP.RootGradedLeviRootSpaces
import ClassicalFPP.RootGradingTransportComplex
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.LowestTypeChamberGrading
import ClassicalFPP.ChamberProjectionSupport

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 140000

open LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

abbrev compactGradingStabilizer (H : 𝔤) :=
  rationalStabilizerCoordinate P.adjoint H

private abbrev gradingRestriction (H : 𝔤) :=
  rationalStabilizerRestriction P.adjoint H

private def gradingStabilizerAmbientPair (H : 𝔤) :
    PairCoordinates (compactGradingStabilizer P H) 𝔤 where
  inclusion := P.inclusion.comp (coordinateTangentMap (gradingRestriction P H))
  adjoint := letI := P.adjoint; Corestrict (M := 𝔤) (gradingRestriction P H).toCoalgHom

private def gradingStabilizerCompactRestriction (H : 𝔤) :
    PairCoordinates.CompactRestriction P.pairCoordinates (gradingStabilizerAmbientPair P H) where
  coordinate := gradingRestriction P H
  tangent := coordinateTangentMap (gradingRestriction P H)
  inclusion_eq := rfl
  tangent_eq D := (coordinateTangentMap_functional (gradingRestriction P H) D).symm
  adjoint_eq := rfl

private theorem gradingStabilizer_fixes (H : 𝔤) :
    (gradingStabilizerAmbientPair P H).adjoint.coact H =
      H ⊗ₜ[ℂ] (1 : compactGradingStabilizer P H) :=
  rationalStabilizerRestriction_fixes P.adjoint H

variable (T : PositiveCartan (ℂ ⊗[ℝ] g₀))
variable (H : T.h)

include T H

private local instance gradingCoordinateFlat :
    Module.Flat ℂ (compactGradingStabilizer P (H : 𝔤)) := by
  letI : Module.Free ℂ (compactGradingStabilizer P (H : 𝔤)) := Module.Free.of_divisionRing ℂ _
  exact Module.Flat.of_free

local notation "K" => gradingStabilizerAmbientPair P (H : 𝔤)
local notation "r" => gradingStabilizerCompactRestriction P (H : 𝔤)
local notation "q₀" => nonnegativeRootSubalgebra T.h H
local notation "l₀" => zeroRealRootSubalgebra T.h H
local notation "n" => positiveRootSubalgebra T.h H

private def gradingParabolicSubcomodule :
    letI := (K).adjoint; TauCeti.Subcomodule ℂ (compactGradingStabilizer P H.val) 𝔤 :=
  fixedCartanRootSubcomodule r T.h H (gradingStabilizer_fixes P H.val) q₀ {z | 0 ≤ z.re} (by
    simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_ofPred_eq])

private def gradingLeviSubcomodule :
    letI := (K).adjoint; TauCeti.Subcomodule ℂ (compactGradingStabilizer P H.val) 𝔤 :=
  fixedCartanRootSubcomodule r T.h H (gradingStabilizer_fixes P H.val) l₀ {z | z.re = 0}
    (zeroRealRootSubalgebra_toSubmodule T.h H)

private def gradingRadicalSubcomodule :
    letI := (K).adjoint; TauCeti.Subcomodule ℂ (compactGradingStabilizer P H.val) 𝔤 :=
  fixedCartanRootSubcomodule r T.h H (gradingStabilizer_fixes P H.val) n {z | 0 < z.re} (by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_ofPred_eq])

private def gradingLeviPair : PairCoordinates (compactGradingStabilizer P H.val) l₀ where
  inclusion :=
    { toFun D := ⟨(K).inclusion D,
        fixedCartan_inclusion_mem_zeroRealRoot r T.h H (gradingStabilizer_fixes P H.val) D⟩
      map_add' D E := Subtype.ext ((K).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((K).inclusion.map_smul z D)
      map_lie' := fun {D E} ↦ Subtype.ext ((K).inclusion.map_lie D E) }
  adjoint := letI := (K).adjoint; (gradingLeviSubcomodule P T H).instComodule

private def gradingParabolicPair : PairCoordinates (compactGradingStabilizer P H.val) q₀ where
  inclusion := (LieSubalgebra.inclusion (zeroRealRootSubalgebra_le_nonnegative T.h H)).comp
    (gradingLeviPair P T H).inclusion
  adjoint := letI := (K).adjoint; (gradingParabolicSubcomodule P T H).instComodule

private abbrev gradingRadicalModule : LieSubmodule ℂ q₀ 𝔤 where
  toSubmodule := (n).toSubmodule
  lie_mem := fun {Y} {_v} hv ↦ nonnegative_lie_positive T.h H Y.property hv

private theorem nonnegativeRootSubalgebra_proper
    (hneg : ∃ α : T.h.root, (α.1 H).re < 0) : q₀ ≠ ⊤ := by
  obtain ⟨α, hα⟩ := hneg
  obtain ⟨v, hv, hne⟩ := α.1.exists_ne_zero
  have hpos : 0 < (α.1 (-H)).re := by rw [map_neg, Complex.neg_re]; exact neg_pos.mpr hα
  have hv' : v ∈ positiveRootSubalgebra T.h (-H) :=
    LieSubmodule.mem_iSup_of_mem α.1.toLinear (LieSubmodule.mem_iSup_of_mem hpos hv)
  have hd : Disjoint (q₀).toSubmodule (positiveRootSubalgebra T.h (-H)).toSubmodule := by
    simpa only [nonnegativeRootSubalgebra, neg_neg] using
      (isCompl_positive_nonpositive_rootSubalgebra T.h (-H)).disjoint.symm
  intro ht
  exact hne (Submodule.disjoint_def.mp hd v (by rw [ht]; trivial) hv')

private theorem gradingParabolic_theta
    (ht : T.h.map (complexificationLieEquiv P.theta).toLieHom = T.h)
    (hH : (H : 𝔤) ∈ P.k) (x : 𝔤) :
    P.theta.toLinearMap.baseChange ℂ x ∈ q₀ ↔ x ∈ q₀ := by
  let θ := complexificationLieEquiv P.theta
  have he : (θ.ofSubalgebras T.h T.h ht) H = H :=
    Subtype.ext (P.complexificationTheta_fixed hH)
  have hn := nonnegativeRootSubalgebra_comap_of_complex_lieEquiv θ T.h T.h ht H
  rw [he] at hn
  change x ∈ (q₀).comap θ.toLieHom ↔ x ∈ q₀
  rw [← hn]

/-- A nonzero imaginary grading gives the actual nonnegative parabolic
and the coordinate Hopf algebra of the compact stabilizer. -/
def properThetaStableParabolicOfGrading
    (hI : ∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀))
    (hH : (H : 𝔤) ∈ P.k)
    (hreal : ∀ α : T.h.root, (α.1 H).im = 0)
    (hpos : ∀ α : T.h.root, T.rootBase.IsPos α → 0 ≤ (α.1 H).re)
    (hneg : ∃ α : T.h.root, (α.1 H).re < 0)
    (ht : T.h.map (complexificationLieEquiv P.theta).toLieHom = T.h) :
    ProperThetaStableParabolic P (compactGradingStabilizer P H.val) where
  C := T
  grading := H
  imaginary_compact := hI
  grading_real := hreal
  adapted := hpos
  q := q₀
  l := l₀
  parabolic_space := nonnegativeRootSubalgebra_root_space T.h H
  levi_space := zeroRealRootSubalgebra_root_space T.h H
  proper := nonnegativeRootSubalgebra_proper T H hneg
  theta_stable := gradingParabolic_theta P T H ht hH
  cartan_le_levi := cartan_le_zeroRealRootSubalgebra T.h H
  levi_le_parabolic := zeroRealRootSubalgebra_le_nonnegative T.h H
  projection := nonnegativeRootLeviProjection T.h H
  projection_levis := nonnegativeRootLeviProjection_left T.h H
  projection_kernel := nonnegativeRootLeviProjection_kernel T.h H
  restriction := gradingRestriction P H.val
  restriction_surjective := rationalStabilizerRestriction_surjective P.adjoint H.val
  restriction_kernel := rationalStabilizerRestriction_kernel P.adjoint H.val
  compactInclusion := coordinateTangentMap (gradingRestriction P H.val)
  compact_differential := coordinateTangentMap_functional (gradingRestriction P H.val)
  ambientPair := K
  parabolicPair := gradingParabolicPair P T H
  leviPair := gradingLeviPair P T H
  ambient_inclusion := rfl
  ambient_adjoint := rfl
  parabolic_inclusion := rfl
  levi_inclusion := rfl
  parabolic_adjoint := letI := (K).adjoint; (gradingParabolicSubcomodule P T H).subtype.map_coact
  levi_adjoint := letI := (K).adjoint; (gradingLeviSubcomodule P T H).subtype.map_coact
  radicalCoaction := letI := (K).adjoint; (gradingRadicalSubcomodule P T H).instComodule
  radical_adjoint := letI := (K).adjoint; (gradingRadicalSubcomodule P T H).subtype.map_coact
  radicalAction := LieModule.toEnd ℂ q₀ (gradingRadicalModule T H)
  radical_lie := fun _ _ ↦ rfl

end ClassicalFPP

namespace ClassicalFPP.BottomLayerCartan

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

include C in
theorem theta_maps_fullCartan :
    Q.C.h.map (complexificationLieEquiv P.theta).toLieHom = Q.C.h := by
  let θ := complexificationLieEquiv P.theta
  have hθ (x : Q.C.h) : (C.thetaCartan x : 𝔤) = θ x.val := by
    change (2 : ℂ) • ((C.includeCompact (C.projectCompact x) : Q.C.h) : 𝔤) -
      (x : 𝔤) = θ x.val
    rw [C.include_eq, C.project_eq, smul_smul,
      show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, add_sub_cancel_left] <;> rfl
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hθ ⟨y, hy⟩) ▸ (C.thetaCartan ⟨y, hy⟩).property
  · intro hx
    refine ⟨(C.thetaCartan ⟨x, hx⟩ : 𝔤), (C.thetaCartan ⟨x, hx⟩).property, ?_⟩
    change θ (C.thetaCartan ⟨x, hx⟩ : 𝔤) = x
    rw [← hθ, C.thetaCartan_involutive]

/-- The compact Cartan element representing the projected parameter. -/
noncomputable def projectedParameterCompactGrading (a : C.Weight) : D.h :=
  (C.exists_projectedParameter_grading a).choose

theorem projectedParameterCompactGrading_root (a : C.Weight) (α : Q.C.h.root) :
    α.1 (C.includeCompact (C.projectedParameterCompactGrading a)) =
      (D.weightForm a (C.root α) : ℂ) :=
  (C.exists_projectedParameter_grading a).choose_spec.2 α

/-- The projected grading represents the weight pairing on all real
compact weights. -/
theorem projectedParameterCompactGrading_weightForm (a x : C.Weight) (hx : C.IsRealWeight x) :
    D.weightForm a x = (x (C.projectedParameterCompactGrading a)).re := by
  let H := C.projectedParameterCompactGrading a
  have hspan (y : C.Weight) (hy : y ∈ Submodule.span ℝ (Set.range C.root)) :
      D.weightForm a y = (y H).re := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨β, rfl⟩ := hy
      change D.weightForm a (C.root β) = (β.1 (C.includeCompact H)).re
      have h := congrArg Complex.re (C.projectedParameterCompactGrading_root a β)
      simpa only [H, Complex.ofReal_re] using h.symm
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add, LinearMap.add_apply, Complex.add_re, hy, hz]
    | smul r y _ hy =>
      rw [map_smul, smul_eq_mul, hy]
      change r * (y H).re = (((r : ℂ) * y H)).re
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact hspan x (C.realWeight_mem_span_restricted_roots x hx)

private theorem projectedParameter_negative_root (a : C.Weight) (ha : C.IsRealWeight a)
    (hne : a ≠ 0) :
    ∃ α : Q.C.h.root, (α.1 (C.includeCompact (C.projectedParameterCompactGrading a))).re < 0 := by
  by_contra! hn
  have hz (α : Q.C.h.root) : D.weightForm a (C.root α) = 0 := by
    let β := Q.C.rootSystem.reflectionPerm α α
    have hb : C.root β = - C.root α := by
      have h : Q.C.rootSystem.root β = - Q.C.rootSystem.root α :=
        (Q.C.rootSystem.root_eq_neg_iff).mpr rfl
      ext T
      exact congrArg (fun x : Module.Dual ℂ Q.C.h ↦ x (C.includeCompact T)) h
    have hp := hn α
    have hm := hn β
    rw [C.projectedParameterCompactGrading_root, Complex.ofReal_re] at hp hm
    rw [hb, map_neg] at hm
    linarith
  have hs : Submodule.span ℝ (Set.range C.root) ≤ LinearMap.ker (D.weightForm a) :=
    Submodule.span_le.mpr (by rintro _ ⟨α, rfl⟩; exact LinearMap.mem_ker.mpr (hz α))
  exact (D.positive a hne).ne' (LinearMap.mem_ker.mp (hs (C.realWeight_mem_span_restricted_roots a ha)))

/-- The coordinate Hopf algebra of the compact centralizer of the
projected parameter. -/
abbrev projectedParameterCompactStabilizer (a : C.Weight) :=
  compactGradingStabilizer P ((C.includeCompact (C.projectedParameterCompactGrading a) : Q.C.h) : 𝔤)

/-- The coordinate algebra of the projected compact stabilizer is
reduced, whether or not the ambient coordinate algebra is of finite type. -/
theorem projectedParameterCompactStabilizer_isReduced (a : C.Weight) :
    IsReduced (C.projectedParameterCompactStabilizer a) :=
  RationalComodule.isReduced_hopf_overComplex

/-- For an ambient coordinate algebra of finite type, complex points
separate the projected compact stabilizer. -/
theorem projectedParameterCompactStabilizer_pointsSeparate
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (a : C.Weight) :
    AlgebraicPointsSeparate (C.projectedParameterCompactStabilizer a) := by
  let r := rationalStabilizerRestriction P.adjoint
    (C.includeCompact (C.projectedParameterCompactGrading a)).val
  letI : Algebra.FiniteType ℂ (C.projectedParameterCompactStabilizer a) :=
    Algebra.FiniteType.of_surjective r.toAlgHom
      (rationalStabilizerRestriction_surjective P.adjoint _)
  letI : IsReduced (C.projectedParameterCompactStabilizer a) :=
    C.projectedParameterCompactStabilizer_isReduced a
  exact RationalComodule.algebraicPointsSeparate_of_reduced_finiteType _

/-- Keep the Cartan subalgebra and change only the regular element
specifying its positive roots. -/
def fullCartanAtPositiveElement (_C : BottomLayerCartan D Q) (E : Q.C.h)
    (hreg : ∀ α : Q.C.h.root, (α.1 E).re ≠ 0) : PositiveCartan 𝔤 :=
  { Q.C with positiveElement := E, regular := hreg }

theorem fullCartanAtPositiveElement_rho
    (E : Q.C.h) (hreg : ∀ α : Q.C.h.root, (α.1 E).re ≠ 0) :
    (C.fullCartanAtPositiveElement E hreg).rho =
      fullHalfSumFor (Q := Q) (C.fullCartanAtPositiveElement E hreg).rootBase := by
  classical
  let T := C.fullCartanAtPositiveElement E hreg
  letI : DecidablePred T.rootBase.IsPos := Classical.decPred _
  change (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : Q.C.h.root ↦ 0 < (α.1 E).re),
      Q.C.rootSystem.root α = _
  have hfilter : Finset.univ.filter (fun α : Q.C.h.root ↦ 0 < (α.1 E).re) =
      Finset.univ.filter T.rootBase.IsPos := by
    exact @Finset.filter_congr Q.C.h.root
      (fun α ↦ 0 < (α.1 E).re) (fun α ↦ T.rootBase.IsPos α)
      (Classical.decPred _) (Classical.decPred _) Finset.univ
      (fun α _ ↦ (T.rootBase_isPos_iff α).symm)
  rw [hfilter]
  exact (signedFullRootWeight_eq_halfSum_of_base (Q := Q) T.rootBase).symm

/-- Change the positive system while retaining the original graded
parabolic, its Levi, and its compact restriction. -/
def originalParabolicAtPositiveElement (H : D.h)
    (hreg : ∀ α : Q.C.h.root, (α.1 (C.includeCompact H)).re ≠ 0)
    (had : ∀ α : Q.C.h.root,
      0 < (α.1 (C.includeCompact H)).re → 0 ≤ (α.1 Q.grading).re) :
    ProperThetaStableParabolic P B :=
  let E := C.fullCartanAtPositiveElement (C.includeCompact H) hreg
  { Q with
    C := E
    adapted := fun α hα ↦ had α ((E.rootBase_isPos_iff α).mp hα) }

/-- The bottom-layer Cartan for a change of full positive system preserving
the compact positive system. Its tangent action and grading are unchanged. -/
def originalBottomLayerCartanAtPositiveElement (H : D.h)
    (hreg : ∀ α : Q.C.h.root, (α.1 (C.includeCompact H)).re ≠ 0)
    (had : ∀ α : Q.C.h.root,
      0 < (α.1 (C.includeCompact H)).re → 0 ≤ (α.1 Q.grading).re)
    (hpos : ∀ β : D.h.root, 0 < (β.1 H).re ↔ 0 < (β.1 D.positiveElement).re) :
    BottomLayerCartan D (C.originalParabolicAtPositiveElement H hreg had) where
  ambientPoints := C.ambientPoints
  leviPoints := C.leviPoints
  ambientConnected := C.ambientConnected
  leviConnected := C.leviConnected
  realAdjoint := C.realAdjoint
  includeCompact := C.includeCompact
  include_eq := C.include_eq
  projectCompact := C.projectCompact
  project_eq := C.project_eq
  tangent := C.tangent
  tangent_eq := C.tangent_eq
  compactGrading := C.compactGrading
  grading_eq := C.grading_eq
  positiveElement := H
  regular := fun α _ ↦ hreg α
  positive_full := fun α _ ↦ ((C.fullCartanAtPositiveElement (C.includeCompact H) hreg).rootBase_isPos_iff α)
  positive_compact := hpos
  form := C.form
  form_agrees := C.form_agrees

/-- The parabolic defined by a nonzero projected parameter in any
positive chamber of the fixed full Cartan. -/
def projectedParameterParabolicAtPositiveElement (E : Q.C.h)
    (hreg : ∀ α : Q.C.h.root, (α.1 E).re ≠ 0)
    (a : C.Weight) (ha : C.IsDominantFor (C.fullCartanAtPositiveElement E hreg).rootBase a)
    (hne : a ≠ 0) : ProperThetaStableParabolic P (C.projectedParameterCompactStabilizer a) := by
  let H := C.projectedParameterCompactGrading a
  let T := C.fullCartanAtPositiveElement E hreg
  refine properThetaStableParabolicOfGrading P T (C.includeCompact H) ?_ ?_ ?_ ?_
    (C.projectedParameter_negative_root a ha.1 hne) C.theta_maps_fullCartan
  · obtain ⟨Y, hY⟩ := (C.exists_projectedParameter_grading a).choose_spec.1
    exact ⟨Y, (C.include_eq H).trans hY⟩
  · rw [C.include_eq]
    exact (H : P.k).property
  · intro α
    change (α.1 (C.includeCompact (C.projectedParameterCompactGrading a))).im = 0
    exact (congrArg Complex.im (C.projectedParameterCompactGrading_root a α)).trans
      (Complex.ofReal_im _)
  · intro α hα
    change 0 ≤ (α.1 (C.includeCompact (C.projectedParameterCompactGrading a))).re
    calc
      0 ≤ D.weightForm a (C.root α) := ha.2 α hα
      _ = _ := ((congrArg Complex.re (C.projectedParameterCompactGrading_root a α)).trans
        (Complex.ofReal_re _)).symm

/-- The centralizer parabolic in the original positive system. -/
def projectedParameterParabolic (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a)
    (hne : a ≠ 0) : ProperThetaStableParabolic P (C.projectedParameterCompactStabilizer a) :=
  C.projectedParameterParabolicAtPositiveElement Q.C.positiveElement Q.C.regular
    a ⟨ha.1, fun α hα ↦ ha.2 α trivial hα⟩ hne

set_option maxHeartbeats 2300000 in
/-- Tangent vectors of the fixed compact Cartan lift to the compact
stabilizer of every grading element of that Cartan. -/
private def projectedParameterTangent (a : C.Weight) :
    { f : D.h →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ (C.projectedParameterCompactStabilizer a) //
      ∀ T : D.h, P.inclusion (coordinateTangentMap
        (gradingRestriction P (C.includeCompact (C.projectedParameterCompactGrading a)).val)
        (f T)) = ((T : P.k) : 𝔤) } := by
  let H := C.projectedParameterCompactGrading a
  let r := gradingRestriction P (C.includeCompact H).val
  have hr := rationalStabilizerRestriction_surjective P.adjoint (C.includeCompact H).val
  let s := Q.compactInclusion.toLinearMap.comp C.tangent
  have hs (T : D.h) : P.inclusion (s T) = ((T : P.k) : 𝔤) := by
    change (P.inclusion.comp Q.compactInclusion) (C.tangent T) = _
    rw [← Q.ambient_inclusion]
    exact (LieHom.congr_fun Q.levi_inclusion (C.tangent T)).symm.trans (C.tangent_eq T)
  have hlift (T : D.h) : ∃ E, coordinateTangentMap r E = s T := by
    apply exists_rationalStabilizer_tangent_lift r hr
      P.adjoint.coact (C.includeCompact H).val
      (rationalStabilizerRestriction_kernel P.adjoint (C.includeCompact H).val) (s T)
    letI := P.adjoint
    change TauCeti.Comodule.coactComponent (tangentFunctional (ℂ ⊗[ℝ] A₀) (s T))
      (C.includeCompact H).val = 0
    rw [P.adjoint_differential, hs, ← C.include_eq T]
    exact congrArg Subtype.val (LieModule.IsTrivial.trivial (C.includeCompact T) (C.includeCompact H))
  have hi := SectionFour.coordinateTangentMap_injective_of_surjective r hr
  let lift (T : D.h) : AlgebraicGroupLieAlgebra ℂ (C.projectedParameterCompactStabilizer a) :=
    (hlift T).choose
  have hLift (T : D.h) : coordinateTangentMap r (lift T) = s T := (hlift T).choose_spec
  let f : D.h →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ (C.projectedParameterCompactStabilizer a) :=
    { toFun := lift
      map_add' T T' := hi (calc
        _ = s (T + T') := hLift (T + T')
        _ = s T + s T' := s.map_add T T'
        _ = _ := by rw [map_add, hLift, hLift])
      map_smul' z T := hi (calc
        _ = s (z • T) := hLift (z • T)
        _ = z • s T := s.map_smul z T
        _ = _ := by simp only [map_smul, hLift, RingHom.id_apply]) }
  exact ⟨f, fun T ↦ (congrArg P.inclusion (hLift T)).trans (hs T)⟩

set_option maxHeartbeats 650000 in
/-- The compact Cartan data for a projected parabolic in an alternate
positive system inducing the original compact positive system. -/
def projectedParameterBottomLayerCartanAtPositiveElement
    (E : Q.C.h) (hreg : ∀ α : Q.C.h.root, (α.1 E).re ≠ 0)
    (K : D.h) (hE : C.includeCompact K = E)
    (hK : ∀ α : D.h.root, 0 < (α.1 K).re ↔ 0 < (α.1 D.positiveElement).re)
    (a : C.Weight) (ha : C.IsDominantFor (C.fullCartanAtPositiveElement E hreg).rootBase a)
    (hne : a ≠ 0)
    (hpoints : AlgebraicPointsSeparate (C.projectedParameterCompactStabilizer a))
    (hconn : ∀ e : C.projectedParameterCompactStabilizer a, e * e = e → e = 0 ∨ e = 1) :
    BottomLayerCartan D (C.projectedParameterParabolicAtPositiveElement E hreg a ha hne) where
  ambientPoints := C.ambientPoints
  leviPoints := hpoints
  ambientConnected := C.ambientConnected
  leviConnected := hconn
  realAdjoint := C.realAdjoint
  includeCompact := C.includeCompact
  include_eq := C.include_eq
  projectCompact := C.projectCompact
  project_eq := C.project_eq
  tangent := (C.projectedParameterTangent a).val
  tangent_eq := (C.projectedParameterTangent a).property
  compactGrading := C.projectedParameterCompactGrading a
  grading_eq := rfl
  positiveElement := K
  regular α _ := by
    change (α.1 (C.includeCompact K)).re ≠ 0
    rw [hE]
    exact hreg α
  positive_full α _ := by
    change (C.fullCartanAtPositiveElement E hreg).rootBase.IsPos α ↔
      0 < (α.1 (C.includeCompact K)).re
    rw [hE]
    exact (C.fullCartanAtPositiveElement E hreg).rootBase_isPos_iff α
  positive_compact := hK
  form := C.form
  form_agrees := C.form_agrees

/-- The same compact Cartan and positive roots for the projected
parabolic. The compact stabilizer is the actual Hopf quotient. -/
def projectedParameterBottomLayerCartan
    (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (hne : a ≠ 0)
    (hpoints : AlgebraicPointsSeparate (C.projectedParameterCompactStabilizer a))
    (hconn : ∀ e : C.projectedParameterCompactStabilizer a, e * e = e → e = 0 ∨ e = 1) :
    BottomLayerCartan D (C.projectedParameterParabolic a ha hne) where
  ambientPoints := C.ambientPoints
  leviPoints := hpoints
  ambientConnected := C.ambientConnected
  leviConnected := hconn
  realAdjoint := C.realAdjoint
  includeCompact := C.includeCompact
  include_eq := C.include_eq
  projectCompact := C.projectCompact
  project_eq := C.project_eq
  tangent := (C.projectedParameterTangent a).val
  tangent_eq := (C.projectedParameterTangent a).property
  compactGrading := C.projectedParameterCompactGrading a
  grading_eq := rfl
  positiveElement := C.positiveElement
  regular := C.regular
  positive_full := C.positive_full
  positive_compact := C.positive_compact
  form := C.form
  form_agrees := C.form_agrees

theorem projectedParameterBottomLayerCartan_contains
    (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (hne : a ≠ 0)
    (hp : AlgebraicPointsSeparate (C.projectedParameterCompactStabilizer a))
    (hc : ∀ e : C.projectedParameterCompactStabilizer a, e * e = e → e = 0 ∨ e = 1) :
    (C.projectedParameterBottomLayerCartan a ha hne hp hc).ContainsLambdaAParabolic a := by
  intro α hα
  change 0 ≤ (α.1 (C.includeCompact (C.projectedParameterCompactGrading a))).re
  change 0 ≤ D.weightForm a (C.root α) at hα
  calc
    0 ≤ D.weightForm a (C.root α) := hα
    _ = _ := ((congrArg Complex.re (C.projectedParameterCompactGrading_root a α)).trans
      (Complex.ofReal_re _)).symm

theorem projectedParameterBottomLayerCartan_levi_orthogonal
    (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (hne : a ≠ 0)
    (α : Q.C.h.root) (hz : (α.1 (C.projectedParameterParabolic a ha hne).grading).re = 0) :
    D.weightForm a (C.root α) = 0 := by
  change (α.1 (C.includeCompact (C.projectedParameterCompactGrading a))).re = 0 at hz
  simpa only [C.projectedParameterCompactGrading_root, Complex.ofReal_re] using hz

end ClassicalFPP.BottomLayerCartan
