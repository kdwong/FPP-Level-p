import ClassicalFPP.ProjectedParameterPair
import ClassicalFPP.ProjectedParameterParabolic
import ClassicalFPP.ParabolicLeviReductive
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.ProductAdjointAction
import ClassicalFPP.RationalAdjointPairRestriction
import ClassicalFPP.RationalComoduleCorestrictionSubmodule
import ClassicalFPP.TensorColinearFactor
import ClassicalFPP.RelativeProjectionData
import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.SectionFourNestedRelativeDegree

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

variable (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (hne : a ≠ 0)

local notation "R" => C.projectedParameterParabolic a ha hne
local notation "S" => C.projectedParameterCompactStabilizer a

theorem projectedParameterParabolic_cartan : (R).C = Q.C := by
  change C.fullCartanAtPositiveElement Q.C.positiveElement Q.C.regular = Q.C
  rfl

private theorem projectedParameterParabolic_root_re (α : Q.C.h.root) :
    (α.1 (R).grading).re = D.weightForm a (C.root α) := by
  change (α.1 (C.includeCompact (C.projectedParameterCompactGrading a))).re = _
  rw [C.projectedParameterCompactGrading_root, Complex.ofReal_re]

/-- The projected parabolic is contained in the original parabolic. -/
theorem projectedParameterParabolic_le (h : C.ContainsLambdaAParabolic a) :
    (R).q ≤ Q.q := by
  change (R).q.toSubmodule ≤ Q.q.toSubmodule
  rw [(R).parabolic_space, Q.parabolic_space]
  apply sup_le_sup le_rfl
  exact iSup_le fun α ↦ iSup_le fun hα ↦
    le_iSup_of_le α (le_iSup_of_le
      (h α (hα.trans_eq (C.projectedParameterParabolic_root_re a ha hne α)))
      le_rfl)

/-- The Levi of the projected parabolic is contained in the original Levi. -/
theorem projectedParameterParabolic_levi_le (h : C.ContainsLambdaAParabolic a) :
    (R).l ≤ Q.l := by
  have hz (α : Q.C.h.root) (hα : (α.1 (R).grading).re = 0) :
      (α.1 Q.grading).re = 0 := by
    have hp : D.weightForm a (C.root α) = 0 :=
      (C.projectedParameterParabolic_root_re a ha hne α).symm.trans hα
    let β := Q.C.rootSystem.reflectionPerm α α
    have hβ : Q.C.rootSystem.root β = -Q.C.rootSystem.root α :=
      Q.C.rootSystem.root_eq_neg_iff.mpr rfl
    have hr : C.root β = -C.root α := by
      ext T
      exact congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w (C.includeCompact T)) hβ
    have hg : β.1 Q.grading = -(α.1 Q.grading) :=
      congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w Q.grading) hβ
    have hneg := h β (by rw [hr, map_neg, hp, neg_zero])
    rw [hg, Complex.neg_re] at hneg
    exact le_antisymm (neg_nonneg.mp hneg) (h α hp.ge)
  change (R).l.toSubmodule ≤ Q.l.toSubmodule
  rw [(R).levi_space, Q.levi_space]
  apply sup_le_sup le_rfl
  exact iSup_le fun α ↦ iSup_le fun hα ↦
    le_iSup_of_le α (le_iSup_of_le (hz α hα) le_rfl)

private theorem projectedParameterCompact_fixes_grading
    (h : C.ContainsLambdaAParabolic a) (hp : AlgebraicPointsSeparate S)
    (hc : ∀ e : S, e * e = e → e = 0 ∨ e = 1) :
    (R).ambientPair.adjoint.coact (Q.grading : 𝔤) = (Q.grading : 𝔤) ⊗ₜ[ℂ] (1 : S) := by
  have ht : Function.Injective (R).compactInclusion := by
    change Function.Injective (coordinateTangentMap (R).restriction)
    exact SectionFour.coordinateTangentMap_injective_of_surjective (R).restriction
      (R).restriction_surjective
  have hi : Function.Injective (R).ambientPair.inclusion := by
    rw [(R).ambient_inclusion]
    exact P.injective_inclusion.comp ht
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ S) :=
    Module.Finite.of_injective (R).ambientPair.inclusion.toLinearMap hi
  letI := (R).ambientPair.adjoint
  letI := TauCeti.Comodule.trivial («R» := ℂ) (C := S) (M := ℂ)
  let G : 𝔤 := Q.grading
  let f := LinearMap.toSpanSingleton ℂ 𝔤 G
  have hf := colinear_of_lieIntertwining_of_connected hp hc f (by
    intro T c
    have hT : (R).ambientPair.inclusion T ∈ (R).l := by
      rw [← (R).levi_inclusion]
      exact ((R).leviPair.inclusion T).property
    have hbr := Q.mem_levi_iff_grading_lie_eq_zero.mp
      (C.projectedParameterParabolic_levi_le a ha hne h hT)
    change f (LinearMap.tensorComponent (tangentFunctional S T) (c ⊗ₜ[ℂ] (1 : S))) =
      LinearMap.tensorComponent (tangentFunctional S T) ((R).ambientPair.adjoint.coact (c • G))
    have h1 : tangentFunctional S T 1 = 0 := by
      change Coalgebra.counit («R» := ℂ) (T.val 1) = 0
      simp
    have hzero : ⁅(R).ambientPair.inclusion T, G⁆ = 0 := by
      change ⁅(R).ambientPair.inclusion T, (Q.grading : 𝔤)⁆ = 0
      rw [← lie_skew, hbr, neg_zero]
    rw [LinearMap.tensorComponent_tmul, h1, zero_smul, map_zero,
      (R).ambient_adjoint_differential]
    let op : Module.End ℂ 𝔤 := ad ℂ 𝔤 ((R).ambientPair.inclusion T)
    have hop : op G = 0 := hzero
    exact ((op.map_smul c G).trans (by rw [hop, smul_zero])).symm)
  have hG := LinearMap.congr_fun hf (1 : ℂ)
  simpa only [f, G, LinearMap.comp_apply, TauCeti.Comodule.trivial_coact_apply,
    LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply_one] using hG.symm

/-- Restriction from the original compact Levi to the projected compact Levi
factors the two restrictions from the ambient compact group. -/
theorem exists_projectedParameterCompact_coordinate
    (h : C.ContainsLambdaAParabolic a) (hp : AlgebraicPointsSeparate S)
    (hc : ∀ e : S, e * e = e → e = 0 ∨ e = 1) :
    ∃ r : B →ₐc[ℂ] S, r.comp Q.restriction = (R).restriction ∧ Function.Surjective r := by
  have hfix := C.projectedParameterCompact_fixes_grading a ha hne h hp hc
  have hker : RingHom.ker Q.restriction.toAlgHom.toRingHom ≤
      RingHom.ker (R).restriction.toAlgHom.toRingHom := by
    rw [Q.restriction_kernel]
    apply (rationalStabilizerIdeal_le_ker_iff P.adjoint.coact
      (Q.grading : 𝔤) (R).restriction.toAlgHom).mpr
    letI := P.adjoint
    rw [(R).ambient_adjoint, corestrict_coact_apply] at hfix
    exact hfix
  let f := Q.restriction.toAlgHom.liftOfSurjective Q.restriction_surjective
    (R).restriction.toAlgHom hker
  have hf : f.comp Q.restriction.toAlgHom = (R).restriction.toAlgHom :=
    AlgHom.liftOfSurjective_comp _ Q.restriction_surjective _ hker
  have hf' (x : A) : f (Q.restriction x) = (R).restriction x := DFunLike.congr_fun hf x
  let r : B →ₐc[ℂ] S := BialgHom.ofAlgHom f (by
    apply AlgHom.ext
    intro b
    obtain ⟨x, rfl⟩ := Q.restriction_surjective b
    change Coalgebra.counit («R» := ℂ) (f (Q.restriction x)) =
      Coalgebra.counit («R» := ℂ) (Q.restriction x)
    rw [hf', CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]) (by
    apply AlgHom.ext
    intro b
    obtain ⟨x, rfl⟩ := Q.restriction_surjective b
    change TensorProduct.map f.toLinearMap f.toLinearMap
      (Coalgebra.comul («R» := ℂ) (Q.restriction x)) =
      Coalgebra.comul («R» := ℂ) (f (Q.restriction x))
    rw [hf', ← CoalgHomClass.map_comp_comul_apply Q.restriction,
      ← CoalgHomClass.map_comp_comul_apply (R).restriction]
    generalize Coalgebra.comul («R» := ℂ) x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [TensorProduct.map_tmul]
      change f (Q.restriction x) ⊗ₜ[ℂ] f (Q.restriction y) =
        (R).restriction x ⊗ₜ[ℂ] (R).restriction y
      rw [hf', hf'])
  refine ⟨r, BialgHom.ext hf', ?_⟩
  intro s
  obtain ⟨x, rfl⟩ := (R).restriction_surjective s
  exact ⟨Q.restriction x, hf' x⟩


section Relative

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

set_option maxHeartbeats 2400000 in
/-- The parabolic of the projected parameter induces a relative parabolic in
the original Levi, with the original projection and compact restrictions. -/
def projectedNestedParabolicData
    (h : C.ContainsLambdaAParabolic a) (hp : AlgebraicPointsSeparate S)
    (hc : ∀ e : S, e * e = e → e = 0 ∨ e = 1)
    (r : B →ₐc[ℂ] S) (hr : r.comp Q.restriction = (R).restriction) :
    SectionFour.NestedNormalizedParabolicData R Q := by
  letI : Module.Free ℂ S := Module.Free.of_divisionRing ℂ S
  letI : Module.Flat ℂ S := Module.Flat.of_free
  let O : GKCoordinates S Q.l := SectionFour.coordinateRestrictedPair Q.leviPair r
  let K := (R).q.comap Q.l.incl
  let j : K →ₗ⁅ℂ⁆ (R).q :=
    { toFun := fun x ↦ ⟨(x : Q.l).val, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  have ht : Function.Injective (R).compactInclusion := by
    change Function.Injective (coordinateTangentMap (R).restriction)
    exact SectionFour.coordinateTangentMap_injective_of_surjective (R).restriction
      (R).restriction_surjective
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ S) :=
    Module.Finite.of_injective (P.inclusion.comp (R).compactInclusion).toLinearMap
      (P.injective_inclusion.comp ht)
  have hinc (T : AlgebraicGroupLieAlgebra ℂ S) :
      (O.inclusion T : 𝔤) = (R).ambientPair.inclusion T := by
    have hn (W : AlgebraicGroupLieAlgebra ℂ B) :
        coordinateTangentMap Q.restriction W = Q.compactInclusion W :=
      tangentFunctional_injective
        ((coordinateTangentMap_functional Q.restriction W).trans (Q.compact_differential W).symm)
    have hm : coordinateTangentMap (R).restriction T = (R).compactInclusion T :=
      tangentFunctional_injective
        ((coordinateTangentMap_functional (R).restriction T).trans ((R).compact_differential T).symm)
    have hcomp : Q.compactInclusion (coordinateTangentMap r T) = (R).compactInclusion T := by
      calc
        Q.compactInclusion (coordinateTangentMap r T) =
            coordinateTangentMap Q.restriction (coordinateTangentMap r T) := (hn _).symm
        _ = coordinateTangentMap (r.comp Q.restriction) T :=
          (LieHom.congr_fun (coordinateTangentMap_comp Q.restriction r) T).symm
        _ = coordinateTangentMap (R).restriction T :=
          congrArg (fun q : A →ₐc[ℂ] S ↦ coordinateTangentMap q T) hr
        _ = (R).compactInclusion T := hm
    calc
      (O.inclusion T : 𝔤) = Q.ambientPair.inclusion (coordinateTangentMap r T) := by
        dsimp only [O, SectionFour.coordinateRestrictedPair, LieHom.comp_apply]
        exact LieHom.congr_fun Q.levi_inclusion (coordinateTangentMap r T)
      _ = P.inclusion (Q.compactInclusion (coordinateTangentMap r T)) :=
        LieHom.congr_fun Q.ambient_inclusion (coordinateTangentMap r T)
      _ = P.inclusion ((R).compactInclusion T) := congrArg P.inclusion hcomp
      _ = (R).ambientPair.inclusion T :=
        (LieHom.congr_fun (R).ambient_inclusion T).symm
  have hdO (T : AlgebraicGroupLieAlgebra ℂ S) (x : Q.l) :
      LinearMap.tensorComponent (tangentFunctional S T) (O.adjoint.coact x) =
        ⁅O.inclusion T, x⁆ := by
    change LinearMap.tensorComponent (tangentFunctional S T)
        (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap (Q.leviPair.adjoint.coact x)) =
      ⁅Q.leviPair.inclusion (coordinateTangentMap r T), x⁆
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply, ← coordinateTangentMap_functional,
      Q.levi_adjoint_differential]
  have hK (T : AlgebraicGroupLieAlgebra ℂ S) : O.inclusion T ∈ K := by
    change (O.inclusion T : 𝔤) ∈ (R).q
    rw [hinc, ← (R).parabolic_inclusion]
    exact ((R).parabolicPair.inclusion T).property
  letI := O.adjoint
  let M := lieStableSubcomoduleOfConnected hp hc K.toSubmodule (by
    intro T x hx
    change LinearMap.tensorComponent (tangentFunctional S T) (O.adjoint.coact x) ∈ K
    rw [hdO]
    exact K.lie_mem (hK T) hx)
  let Oq : GKCoordinates S K :=
    { inclusion :=
        { toFun := fun T ↦ ⟨O.inclusion T, hK T⟩
          map_add' := fun x y ↦ Subtype.ext (O.inclusion.map_add x y)
          map_smul' := fun c x ↦ Subtype.ext (O.inclusion.map_smul c x)
          map_lie' := Subtype.ext (O.inclusion.map_lie _ _) }
      adjoint := M.instComodule }
  have hi : K.incl.comp Oq.inclusion = O.inclusion := rfl
  have hadj : (K.incl.toLinearMap.rTensor S).comp Oq.adjoint.coact =
      O.adjoint.coact.comp K.incl.toLinearMap :=
    M.subtype.map_coact
  have hdq := adjointDifferential_of_injective O Oq K.incl Subtype.val_injective hi hadj hdO
  have hj (T : AlgebraicGroupLieAlgebra ℂ S) : j (Oq.inclusion T) = (R).parabolicPair.inclusion T := by
    apply Subtype.ext
    exact (hinc T).trans (DFunLike.congr_fun (R).parabolic_inclusion T).symm
  have hambient : corestrictRationalComodule r.toCoalgHom Q.ambientPair.adjoint =
      (R).ambientPair.adjoint := by
    letI := P.adjoint
    rw [Q.ambient_adjoint, (R).ambient_adjoint]
    change corestrictRationalComodule r.toCoalgHom
        (corestrictRationalComodule Q.restriction.toCoalgHom P.adjoint) =
      corestrictRationalComodule (R).restriction.toCoalgHom P.adjoint
    exact (corestrictRationalComodule_comp Q.restriction r P.adjoint).trans
      (congrArg (fun f : A →ₐc[ℂ] S ↦
        corestrictRationalComodule f.toCoalgHom P.adjoint) hr)
  have hbase : (Q.l.incl.toLinearMap.rTensor S).comp O.adjoint.coact =
      (R).ambientPair.adjoint.coact.comp Q.l.incl.toLinearMap := by
    apply LinearMap.ext
    intro x
    change TensorProduct.map Q.l.incl.toLinearMap LinearMap.id
        (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap
          (Q.leviPair.adjoint.coact x)) =
      (R).ambientPair.adjoint.coact (Q.l.incl x)
    let r₀ : B →ₗ[ℂ] S := r.toCoalgHom.toLinearMap
    let F : (𝔤 ⊗[ℂ] B) →ₗ[ℂ] (𝔤 ⊗[ℂ] S) :=
      TensorProduct.map (LinearMap.id : 𝔤 →ₗ[ℂ] 𝔤) r₀
    have ht : F ((Q.l.incl.toLinearMap.rTensor B) (Q.leviPair.adjoint.coact x)) =
        F (Q.ambientPair.adjoint.coact (Q.l.incl x)) :=
      congrArg F (LinearMap.congr_fun Q.levi_adjoint x)
    have he : TensorProduct.map Q.l.incl.toLinearMap LinearMap.id
        (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap
          (Q.leviPair.adjoint.coact x)) =
        TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap
          (Q.ambientPair.adjoint.coact (Q.l.incl x)) := by
      simpa only [F, r₀, LinearMap.comp_apply, LinearMap.rTensor_def, TensorProduct.map_map,
        LinearMap.id_comp, LinearMap.comp_id] using ht
    trace "relative parabolic: restricted Levi inclusion"
    exact he.trans (congrArg (fun c : TauCeti.Comodule ℂ S 𝔤 ↦
      c.coact (Q.l.incl x)) hambient)
  have hja : (j.toLinearMap.rTensor S).comp Oq.adjoint.coact =
      (R).parabolicPair.adjoint.coact.comp j.toLinearMap := by
    let f := Q.l.incl.toLinearMap.comp K.incl.toLinearMap
    have hf : (f.rTensor S).comp Oq.adjoint.coact =
        (R).ambientPair.adjoint.coact.comp f := by
      dsimp only [f]
      rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, hadj,
        ← LinearMap.comp_assoc, hbase, LinearMap.comp_assoc]
    exact rTensor_colinear_of_injective_factor (R).q.incl.toLinearMap
      Subtype.val_injective j.toLinearMap f Oq.adjoint.coact
      (R).parabolicPair.adjoint.coact (R).ambientPair.adjoint.coact rfl
      (R).parabolic_adjoint hf
  let p := (R).projection.comp j
  have hpi : p.comp Oq.inclusion = (R).leviPair.inclusion := by
    apply LieHom.ext
    intro T
    change (R).projection (j (Oq.inclusion T)) = _
    rw [hj]
    exact DFunLike.congr_fun (R).parabolic_projection_inclusion T
  have hpa : (p.toLinearMap.rTensor S).comp Oq.adjoint.coact =
      (R).leviPair.adjoint.coact.comp p.toLinearMap := by
    letI := Oq.adjoint
    letI := (R).parabolicPair.adjoint
    letI := (R).leviPair.adjoint
    exact ((⟨(R).projection.toLinearMap, (R).projection_rational⟩ :
      TauCeti.Comodule.Hom ℂ S (R).q (R).l).comp ⟨j.toLinearMap, hja⟩).map_coact
  have ho : EnvelopingCoaction.PreservesBracket O.adjoint :=
    corestrict_preserves_bracket Q.leviPair.adjoint Q.levi_preservesBracket r
  have hq : EnvelopingCoaction.PreservesBracket Oq.adjoint :=
    EnvelopingCoaction.preservesBracket_of_injective _ _ ho K.incl Subtype.val_injective hadj
  letI : O.Presentation :=
    (inferInstance : (R).ambientPair.Presentation).subalgebra O (LieHom.ext hinc) hbase
  letI : Oq.Presentation :=
    (inferInstance : O.Presentation).subalgebra Oq hi hadj
  let N := SectionFour.relativeDataOfProjection Q.leviPair (R).leviPair O
    (SectionFour.coordinatePairRestriction Q.leviPair r) K Oq hi hadj p hpi hpa ho hq hdq
    (R).levi_preservesBracket (R).levi_adjoint_differential
  refine ⟨C.projectedParameterParabolic_cartan a ha hne,
    C.projectedParameterParabolic_le a ha hne h, C.projectedParameterParabolic_levi_le a ha hne h,
    N, rfl, fun _ ↦ rfl, hr, ?_⟩
  rw [LinearMap.range_comp, N.radical_range, ← Submodule.map_comp]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (R).projection (j y) = 0 := hy
    exact ⟨((R).projection_kernel (j y)).mp hy', (y : Q.l).property⟩
  · rintro ⟨hu, hl⟩
    let y : K := ⟨⟨x, hl⟩, (R).radical_le_parabolic hu⟩
    have hy : (R).projection (j y) = 0 := ((R).projection_kernel (j y)).mpr hu
    exact ⟨y, hy, rfl⟩

/-- The relative data for the projected parameter and the original parabolic. -/
def projectedNestedParabolic
    (h : C.ContainsLambdaAParabolic a) (hp : AlgebraicPointsSeparate S)
    (hc : ∀ e : S, e * e = e → e = 0 ∨ e = 1) :
    SectionFour.NestedNormalizedParabolicData R Q := by
  let hex := C.exists_projectedParameterCompact_coordinate a ha hne h hp hc
  exact C.projectedNestedParabolicData a ha hne h hp hc
    hex.choose hex.choose_spec.1


end Relative

private theorem originalRadical_le_projectedParameterRadical
    (h : C.ContainsLambdaAParabolic a) : Q.u ≤ (R).u := by
  have hpos (α : Q.C.h.root) (hα : 0 < (α.1 Q.grading).re) :
      0 < (α.1 (R).grading).re := by
    rw [C.projectedParameterParabolic_root_re a ha hne α]
    by_contra! hn
    let β := Q.C.rootSystem.reflectionPerm α α
    have hβ : Q.C.rootSystem.root β = -Q.C.rootSystem.root α :=
      Q.C.rootSystem.root_eq_neg_iff.mpr rfl
    have hr : C.root β = -C.root α := by
      ext T
      exact congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w (C.includeCompact T)) hβ
    have hg : β.1 Q.grading = -(α.1 Q.grading) :=
      congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w Q.grading) hβ
    have hb := h β (by rwa [hr, map_neg, neg_nonneg])
    rw [hg, Complex.neg_re, neg_nonneg] at hb
    exact (not_lt_of_ge hb) hα
  change Q.u.toSubmodule ≤ (R).u.toSubmodule
  simp only [ProperThetaStableParabolic.u, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
  by_cases hb : rootSpace Q.C.h (χ : Q.C.h → ℂ) = ⊥
  · simp only [hb, LieSubmodule.bot_toSubmodule, bot_le]
  · let w : LieModule.Weight ℂ Q.C.h 𝔤 := ⟨χ, hb⟩
    have hw : w.IsNonZero := by
      intro hw
      have hz : χ = 0 := DFunLike.coe_injective hw
      simp [hz] at hχ
    let α : Q.C.h.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    exact le_iSup_of_le χ (le_iSup_of_le (hpos α hχ) le_rfl)

theorem projectedParameterRadical_split (h : C.ContainsLambdaAParabolic a) :
    (R).u.toSubmodule = Q.u.toSubmodule ⊔ ((R).u.toSubmodule ⊓ Q.l.toSubmodule) := by
  have hu := C.originalRadical_le_projectedParameterRadical a ha hne h
  have hu' : Q.u.toSubmodule ≤ (R).u.toSubmodule := hu
  apply le_antisymm ?_ (sup_le hu' inf_le_left)
  intro x hx
  let y : Q.q := ⟨x, C.projectedParameterParabolic_le a ha hne h
    ((R).radical_le_parabolic hx)⟩
  let z := Q.projection y
  let zq := LieSubalgebra.inclusion Q.levi_le_parabolic z
  have hz : Q.projection (y - zq) = 0 := by
    change Q.projection (y - LieSubalgebra.inclusion Q.levi_le_parabolic z) = 0
    rw [map_sub, Q.projection_levis, sub_self]
  have hxu : x - (z : 𝔤) ∈ Q.u := (Q.projection_kernel (y - zq)).mp hz
  have hzR : (z : 𝔤) ∈ (R).u := by
    have he : x - (x - (z : 𝔤)) = (z : 𝔤) := by abel
    rw [← he]
    exact (R).u.sub_mem hx (hu hxu)
  exact Submodule.mem_sup.mpr
    ⟨x - (z : 𝔤), hxu, (z : 𝔤), ⟨hzR, z.property⟩, sub_add_cancel _ _⟩

/-- The middle degree of the projected parabolic is the sum of the original
middle degree and the relative middle degree inside its Levi. -/
theorem projectedNestedParabolic_degree_add [P.pairCoordinates.Presentation]
    [Q.ambientPair.Presentation]
    (h : C.ContainsLambdaAParabolic a) (hp : AlgebraicPointsSeparate S)
    (hc : ∀ e : S, e * e = e → e = 0 ∨ e = 1)
    (hA : AlgebraicPointsSeparate A) :
    (R).degree = Q.degree + (C.projectedNestedParabolic a ha hne h hp hc).relative.degree :=
  (C.projectedNestedParabolic a ha hne h hp hc).degree_add hA
    (C.originalRadical_le_projectedParameterRadical a ha hne h)
    (C.projectedParameterRadical_split a ha hne h)

end ClassicalFPP.BottomLayerCartan
