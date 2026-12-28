import ClassicalFPP.DegreeZeroShiftedIsotypic
import ClassicalFPP.RationalConnectedIntertwiners

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

private theorem compactGradingElement_eq :
    Q.compactGradingElement = (C.compactGrading : P.k) := by
  apply Subtype.ext
  exact (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)

/-- The scalar of the least normalized grading in compact degree zero
is the shifted highest weight evaluated on the grading element. -/
theorem normalizedGradingScalar_eq_shiftedWeight_of_degree_zero
    (hdeg : Q.degree = 0) (ξ : C.Weight) :
    ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi =
      (ξ + C.noncompactShift) C.compactGrading := by
  have ht : Q.leviPair.inclusion (C.tangent C.compactGrading) = Q.gradingInLevi := by
    apply Subtype.ext
    exact (C.tangent_eq C.compactGrading).trans
      (congrArg Subtype.val C.compactGradingElement_eq).symm
  have h := Q.determinantTrace_tangent (C.tangent C.compactGrading)
  rw [ht, C.determinantCharacter_eq_noncompact_of_degree_zero hdeg,
    Q.noncompactDeterminantCharacter_shift C] at h
  rw [LinearMap.add_apply, h]

/-- In degree zero the grading element acts on a simple compact type
by evaluation of its highest weight. -/
theorem compactType_grading_scalar_of_degree_zero
    (hdeg : Q.degree = 0) (δ : CompactType A₀) (η : C.Weight)
    (hη : D.IsHighestWeight δ η) (w : Fin δ.dim → ℂ) :
    (P.compactTypeGKModule C.ambientPoints δ).action Q.compactGradingElement w =
      η C.compactGrading • w := by
  let T := P.compactTypeGKModule C.ambientPoints δ
  letI := δ.action
  letI : TauCeti.Comodule ℂ A T.V := δ.action
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  let G := Q.compactGradingElement
  let a := η C.compactGrading
  let E := (T.action G).eigenspace a
  have hstable (x : P.k) (v : T.V) (hv : v ∈ E) : T.action x v ∈ E := by
    have hcomm : ⁅G, x⁆ = 0 := by
      apply Subtype.ext
      exact Q.mem_levi_iff_grading_lie_eq_zero.mp
        (Q.compactLie_le_levi_of_degree_zero C.ambientPoints hdeg x.property)
    have h := LinearMap.congr_fun (T.action.map_lie G x) v
    rw [hcomm, map_zero, LinearMap.zero_apply] at h
    change (0 : T.V) = T.action G (T.action x v) - T.action x (T.action G v) at h
    apply Module.End.mem_eigenspace_iff.mpr
    rw [sub_eq_zero.mp h.symm, Module.End.mem_eigenspace_iff.mp hv, map_smul]
  have hdiff (t : AlgebraicGroupLieAlgebra ℂ A) (v : T.V) (hv : v ∈ E) :
      lieAction T.V t v ∈ E := by
    have ht : T.action ((P.compactLiePair C.ambientPoints).inclusion t) v = lieAction T.V t v := by
      change lieAction (Fin δ.dim → ℂ) (P.compactTangentEquiv ((P.compactLiePair C.ambientPoints).inclusion t)) v = _
      rw [P.compactTangentEquiv_pairInclusion]
      rfl
    exact ht ▸ hstable ((P.compactLiePair C.ambientPoints).inclusion t) v hv
  let S := lieStableSubcomoduleOfConnected C.ambientPoints C.ambientConnected E hdiff
  have hE : S.toSubmodule = E :=
    lieStableSubcomoduleOfConnected_toSubmodule C.ambientPoints C.ambientConnected E hdiff
  have hsimple : ∀ U : TauCeti.Subcomodule ℂ A T.V, U = ⊥ ∨ U = ⊤ := δ.simple.2
  have hnv : ∃ v : T.V, v ≠ 0 ∧ T.action G v = a • v := by
    obtain ⟨v, hv, hcart, _⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D δ η).mp hη
    refine ⟨v, hv, ?_⟩
    exact (congrArg (fun x ↦ T.action x v) C.compactGradingElement_eq).trans
      (hcart C.compactGrading)
  have htop : E = ⊤ := by
    rcases hsimple S with hb | ht
    · obtain ⟨v, hv, hcart⟩ := hnv
      have hvE : v ∈ E := Module.End.mem_eigenspace_iff.mpr hcart
      rw [← hE, TauCeti.Subcomodule.toSubmodule_eq_bot.mpr hb, Submodule.mem_bot] at hvE
      exact (hv hvE).elim
    · exact hE.symm.trans (TauCeti.Subcomodule.toSubmodule_eq_top.mpr ht)
  have hall (y : T.V) : T.action G y = a • y :=
    Module.End.mem_eigenspace_iff.mp (show y ∈ E by rw [htop]; exact Submodule.mem_top)
  exact hall w

/-- Every vector of an ambient isotypic space has the grading scalar
of its highest weight when the compact nilradical is zero. -/
theorem degreeZero_isotypic_le_grading_eigenspace
    (hdeg : Q.degree = 0) (X : Representations.{u} P.pairCoordinates)
    (δ : CompactType A₀) (η : C.Weight) (hη : D.IsHighestWeight δ η) :
    δ.isotypic X.coaction ≤ (X.action (Q.grading : 𝔤)).eigenspace (η C.compactGrading) := by
  let T := P.compactTypeGKModule C.ambientPoints δ
  letI := δ.action
  letI : TauCeti.Comodule ℂ A T.V := δ.action
  letI := X.coaction
  obtain ⟨t, ht⟩ := P.compactLiePair_full C.ambientPoints Q.compactGradingElement
  have ht' : P.inclusion t = (Q.grading : 𝔤) :=
    (DFunLike.congr_fun (P.compactLiePair_inclusion C.ambientPoints) t).symm.trans
      (congrArg Subtype.val ht)
  refine iSup_le fun f _ hv ↦ ?_
  obtain ⟨v, rfl⟩ := hv
  have hT : coactComponent (tangentFunctional A t) v = η C.compactGrading • v := by
    have h : T.action ((P.compactLiePair C.ambientPoints).inclusion t) v = lieAction T.V t v := by
      change lieAction (Fin δ.dim → ℂ) (P.compactTangentEquiv ((P.compactLiePair C.ambientPoints).inclusion t)) v = _
      rw [P.compactTangentEquiv_pairInclusion]
      rfl
    rw [ht] at h
    exact h.symm.trans (C.compactType_grading_scalar_of_degree_zero hdeg δ η hη v)
  have hX := LinearMap.congr_fun (X.differential t) (f v)
  apply Module.End.mem_eigenspace_iff.mpr
  rw [← ht']
  exact hX.trans ((differential_natural t f v).trans
    ((congrArg f hT).trans (map_smul f _ _)))

/-- Every occurring compact highest weight in an embedded submodule of
degree-zero normalized induction has grading at least that of the
inducing coefficient, with equality of real parts only at its exact scalar. -/
theorem degreeZero_grading_bounds_of_occurring_highestWeight
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair) (s : ℂ)
    (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    (X : Representations.{u} P.pairCoordinates)
    (i : X ⟶ Q.rightCohomologicalInduction Q.degree Z) (hi : Function.Injective (linearMap i))
    (δ : CompactType A₀) (η : C.Weight)
    (hδ : δ.Occurs X.coaction) (hη : D.IsHighestWeight δ η) :
    s.re ≤ (η C.compactGrading).re ∧ ((η C.compactGrading).re ≤ s.re → η C.compactGrading = s) := by
  letI := δ.action
  letI := X.coaction
  obtain ⟨f, hf⟩ := hδ
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let R := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap
  let Res := restrictCompactFunctor Q.compactPairRestriction
  let W := Q.normalizedCoinduced.{u, u, u} Z
  let ε : R Q.degree ⋙ Res ≅ 𝟭 (Representations.{u} Q.ambientPair) := by
    rw [hdeg]
    exact Q.degreeZeroDerivedZuckermanRestrictionIso C.ambientPoints C.ambientConnected hdeg
  let p := Res.map i ≫ ε.hom.app W
  have hp : Function.Injective (linearMap p) :=
    (injective_of_mono (ε.hom.app W)).comp hi
  have hfv : f v ∈ δ.isotypic X.coaction :=
    (le_iSup (fun g : Hom ℂ A (Fin δ.dim → ℂ) X.V ↦ LinearMap.range g.toLinearMap) f) ⟨v, rfl⟩
  have hfv' := Module.End.mem_eigenspace_iff.mp
    (C.degreeZero_isotypic_le_grading_eigenspace hdeg X δ η hη hfv)
  let w := linearMap p (f v)
  have hw : W.action (Q.grading : 𝔤) w = η C.compactGrading • w := by
    exact ((morphism_intertwines p).1 (Q.grading : 𝔤) (f v)).symm.trans
      ((congrArg (linearMap p) hfv').trans (map_smul (linearMap p) _ _))
  obtain ⟨t, ht⟩ := Q.exists_compactLeviTangent_grading C.ambientPoints
  letI := W.coaction
  let G : Module.End ℂ W.V := coactComponent (tangentFunctional B t)
  have hA : W.action (Q.grading : 𝔤) = G := ht ▸ W.differential t
  have hw' : w ∈ G.eigenspace (η C.compactGrading) :=
    Module.End.mem_eigenspace_iff.mpr ((LinearMap.congr_fun hA w).symm.trans hw)
  have hw₀ : w ≠ 0 := fun h ↦ hv (hp (h.trans (map_zero (linearMap p)).symm))
  have hspace := Q.normalizedCoinduced_lowest_grading Z t ht s hs
  refine ⟨?_, fun hl ↦ ?_⟩
  · by_contra! hl
    have hzero := hspace.2.1 _ hl
    rw [hzero, Submodule.mem_bot] at hw'
    exact hw₀ hw'
  · have he := hspace.2.2 _ hl w hw'
    let a := Q.normalizedOppositeToCoinduced Z
    let j := compactLieInducedGenerator Q.oppositeParabolic (Q.normalizedOppositeAction Z)
    let u := Q.normalizedCoinductionCounit Z w
    have hgen : W.action (Q.grading : 𝔤) (linearMap a (j u)) =
        s • linearMap a (j u) := by
      exact ((morphism_intertwines a).1 (Q.grading : 𝔤) (j u)).symm.trans
        ((congrArg (linearMap a) (Q.normalizedOppositeGenerator_grading Z s hs u)).trans
          (map_smul (linearMap a) _ _))
    have hw'' : W.action (Q.grading : 𝔤) w = s • w := by
      change linearMap a (j u) = w at he
      exact (congrArg (W.action (Q.grading : 𝔤)) he).symm.trans
        (hgen.trans (congrArg (s • ·) he))
    exact sub_eq_zero.mp ((smul_eq_zero.mp (show (η C.compactGrading - s) • w = 0 by
      rw [sub_smul, hw.symm.trans hw'', sub_self])).resolve_right hw₀)

end ClassicalFPP.BottomLayerCartan
