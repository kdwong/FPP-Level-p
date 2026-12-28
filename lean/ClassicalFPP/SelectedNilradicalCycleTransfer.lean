import ClassicalFPP.NilradicalTopCycleMaps
import ClassicalFPP.PrescribedLeviLowestCohomologySurvival
import ClassicalFPP.PrescribedLeviTopNilradicalType
import ClassicalFPP.RationalCompactCompleteReducibility
import ClassicalFPP.InvariantMultiplicitySubquotient
import ClassicalFPP.CompactTypeSubquotientTransfer

noncomputable section

set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

open CategoryTheory TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open ClassicalFPP.LieCochain Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hB" => C.leviPoints
local notation "hC" => C.ambientPoints
local notation "R" => Q.noncompactRadicalDegree
local notation "N₀" => P.k.comap Q.u.incl
local notation:max "Y" M:arg => restrictCompact Q.compactPairRestriction M
local notation:max "J" M:arg => Q.nilradicalComplexAtLevi hB (Y M)
local notation:max "H" M:arg => Q.nilradicalCohomology hB M (0 + R)
local notation:max "Z" M:arg τ:arg => Q.topNilradicalMultiplicityCycles hB (Y M) (T := Fin (τ).dim → ℂ)

set_option maxHeartbeats 1350000 in
/-- A top cocycle in the source can be chosen whose image under the
selected quotient is a nonzero top cocycle for the prescribed type. -/
theorem exists_prescribedTopCycle_surviving_quotient
    {M N : Representations.{u} P.pairCoordinates} (q : M ⟶ N) (hq : Function.Surjective (linearMap q))
    (δ : CompactType A₀) (μ : C.Weight) (hδ : D.IsHighestWeight δ μ)
    (hocc : δ.Occurs N.coaction)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    letI := τ.action
    ∃ z : Z M τ, Q.mapTopNilradicalMultiplicityCycles hB q z ≠ 0 := by
  letI := δ.action
  letI := M.coaction
  letI := N.coaction
  letI := τ.action
  obtain ⟨a₀, ha₀⟩ := hocc
  let q₀ := toComoduleHom (morphism_intertwines q)
  have hlift := postcompose_surjective C.ambient_isLinearlyReductive q₀ hq a₀
  obtain ⟨a, ha⟩ := hlift
  have ha' : a.toLinearMap ≠ 0 := by
    intro hzero
    apply ha₀
    rw [show a = 0 from Hom.ext (LinearMap.congr_fun hzero), map_zero] at ha
    exact congrArg Hom.toLinearMap ha.symm
  have ha₀i := simple_hom_injective δ.action N.coaction δ.simple.2 a₀ ha₀
  have htop := C.exists_compactLeviType_in_topNilradicalCocycles_pair_with_evaluation M δ μ hδ a ha'
  obtain ⟨σ, ζ, hσ, hζ, g, φ, f, hgi, _, hf, heval⟩ := htop
  have hξ : ξ = ζ := add_right_cancel (hshift.symm.trans hζ)
  letI := σ.action
  letI := ((J M).term (0 + R)).coaction
  letI := ((J N).term (0 + R)).coaction
  letI := ((J M).term (0 + R + 1)).coaction
  have hequiv := C.exists_rationalEquiv_of_same_leviHighestWeight τ.simple σ.simple ζ
    (hξ ▸ hτ) hσ
  obtain ⟨e, he⟩ := hequiv
  let e₀ : Hom ℂ B (Fin τ.dim → ℂ) (Fin σ.dim → ℂ) := ⟨e.toLinearMap, he⟩
  let z : Z M τ := ⟨f.comp e₀, ⟨fun v ↦ (hf (e₀ v)).1,
    Hom.ext fun v ↦ (hf (e₀ v)).2⟩⟩
  let t := φ.symm 1
  obtain ⟨v, hv⟩ := @exists_ne (Fin τ.dim → ℂ) τ.simple.1 0
  have hg₀ : g (e v) ≠ 0 := by
    intro hzero
    apply hv
    apply e.injective
    apply hgi
    rw [hzero, map_zero, map_zero]
  have hneq : a₀ (g (e v)) ≠ 0 := fun hz ↦ hg₀ (ha₀i (hz.trans a₀.map_zero.symm))
  refine ⟨z, fun hz ↦ hneq ?_⟩
  have hm := Q.mapTopNilradicalMultiplicityCycles_evaluation hB q z v t
  let rN := (mixedCochainRestriction (V := N.V) (N₀).incl.toLinearMap
    Q.transverseRadicalSection 0 R).comp (Q.nilradicalCochainEval hB (Y N) (0 + R)).toLinearMap
  have hzv : (Q.mapTopNilradicalMultiplicityCycles hB q z).val v = 0 :=
    congrArg (fun u : Z N τ ↦ u.val v) hz
  have hzero := (congrArg rN hzv).trans rN.map_zero
  have hleft : rN ((Q.mapTopNilradicalMultiplicityCycles hB q z).val v) 0 t = 0 :=
    LinearMap.congr_fun (AlternatingMap.congr_fun hzero 0) t
  have hright := (heval (e v) t).trans
    ((congrArg (fun c : ℂ ↦ c • a (g (e v))) (φ.apply_symm_apply 1)).trans
      (one_smul ℂ (a (g (e v)))))
  have hqa : linearMap q (a (g (e v))) = a₀ (g (e v)) :=
    DFunLike.congr_fun ha (g (e v))
  exact hqa.symm.trans ((congrArg (linearMap q) hright.symm).trans (hm.symm.trans hleft))


local notation:max "topClass" M:arg τ:arg =>
  (Q.nilradicalMultiplicityCycleClass hB (Y M) (U := Fin (τ).dim → ℂ) (0 + R)).comp
    (Submodule.inclusion (inf_le_right : Z M τ ≤ _))

/-- In the boundary degree every multiplicity class has a unique representative
in the top transverse filtration term. -/
private theorem prescribedTopClass_bijective_of_gradingBound
    (M : Representations.{u} P.pairCoordinates)
    (μ lam : C.Weight) (hdom : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      0 ≤ (μ (D.coroot α)).re)
    (hlam : C.IsLambdaA μ lam) (hq : C.ContainsLambdaAParabolic lam)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (hM : ∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re ≤ (γ C.compactGrading).re) :
    letI := τ.action
    Function.Bijective (topClass M τ) := by
  let _ := τ.action
  have hex := C.prescribedLevi_gradedExactness_below_top_of_pairGradingBound M
    C.ambient_isLinearlyReductive C.levi_isLinearlyReductive μ lam hM hdom hlam hq τ ξ hτ hshift
  let U := Fin τ.dim → ℂ
  let F := Q.nilradicalMultiplicityFiltration hB (Y M) (U := U)
  let d := Q.nilradicalMultiplicityDifferential hB (Y M) (U := U)
  have hclass (n : ℕ) (hn : n = R) :
      Function.Bijective ((Q.nilradicalMultiplicityCycleClass hB (Y M) (U := U) n).comp
        (Submodule.inclusion (inf_le_right : F n R ⊓ (d n).ker ≤ (d n).ker))) := by
    subst n
    exact ⟨Q.nilradicalTopMultiplicityCycleClass_injective hB (Y M) (U := U)
        C.levi_isLinearlyReductive hC R (fun a r h ↦ hex a r (by omega)),
      Q.nilradicalTopMultiplicityCycleClass_surjective hB (Y M) (U := U)
        C.levi_isLinearlyReductive hC R (fun a r _ hr ↦ hex a r hr)⟩
  exact hclass (0 + R) (Nat.zero_add R)

local notation:max "cohomMap" f:arg τ:arg =>
  postcompose (U := Fin (τ).dim → ℂ)
    (toComoduleHom (morphism_intertwines (Q.mapNilradicalCohomology hB f (0 + R))))

/-- Naturality of the class of a top cocycle on compact multiplicity spaces. -/
private theorem topClass_natural {M N : Representations.{u} P.pairCoordinates} (f : M ⟶ N)
    (τ : LeviCompactType B) :
    letI := τ.action
    letI := (H M).coaction
    letI := (H N).coaction
    ∀ z : Z M τ, (topClass N τ) (Q.mapTopNilradicalMultiplicityCycles hB f z) =
      (cohomMap f τ) ((topClass M τ) z) := by
  let _ := τ.action
  let _ := (H M).coaction
  let _ := (H N).coaction
  let _ := ((J N).cohomology (0 + R)).coaction
  exact fun z ↦ Hom.ext (Q.mapTopNilradicalMultiplicityCycles_class hB f z)

/-- The inclusion is injective on the prescribed cohomology multiplicity
and the quotient is nonzero on it. The grading bound descends to the
submodule and its quotient by complete reducibility for the compact group. -/
private theorem selected_nilradicalMultiplicity_maps_of_gradingBound
    {I S X : Representations.{u} P.pairCoordinates} (i : S ⟶ I) (p : S ⟶ X)
    (hi : Function.Injective (linearMap i)) (hp : Function.Surjective (linearMap p))
    (δ : CompactType A₀) (μ lam : C.Weight) (hδ : D.IsHighestWeight δ μ)
    (hocc : δ.Occurs X.coaction) (hlam : C.IsLambdaA μ lam) (hq : C.ContainsLambdaAParabolic lam)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (hI : ∀ (σ : CompactType A₀) γ, σ.Occurs I.coaction →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re ≤ (γ C.compactGrading).re) :
    letI := τ.action
    letI := (H S).coaction
    letI := (H I).coaction
    letI := (H X).coaction
    Function.Injective (cohomMap i τ) ∧ ∃ z, (cohomMap p τ) z ≠ 0 := by
  let _ := τ.action
  let _ := (H S).coaction
  let _ := (H I).coaction
  let _ := (H X).coaction
  have hS (σ : CompactType A₀) (γ : C.Weight) (ho : σ.Occurs S.coaction)
      (hσ : D.IsHighestWeight σ γ) : (μ C.compactGrading).re ≤ (γ C.compactGrading).re := by
    let _ := σ.action
    let _ := S.coaction
    let _ := I.coaction
    obtain ⟨g, hg⟩ := ho
    refine hI σ γ ?_ hσ
    refine ⟨(toComoduleHom (morphism_intertwines i)).comp g, fun he ↦ hg ?_⟩
    exact LinearMap.ext fun v ↦ hi ((LinearMap.congr_fun he v).trans (map_zero (linearMap i)).symm)
  have hX (σ : CompactType A₀) (γ : C.Weight) (ho : σ.Occurs X.coaction)
      (hσ : D.IsHighestWeight σ γ) : (μ C.compactGrading).re ≤ (γ C.compactGrading).re := by
    let _ := σ.action
    let _ := S.coaction
    let _ := X.coaction
    obtain ⟨g, hg⟩ := ho
    have hlift := postcompose_surjective C.ambient_isLinearlyReductive
      (toComoduleHom (morphism_intertwines p)) hp g
    obtain ⟨f, hf⟩ := hlift
    refine hS σ γ ⟨f, fun he ↦ hg ?_⟩ hσ
    apply LinearMap.ext
    intro v
    exact (DFunLike.congr_fun hf v).symm.trans
      ((congrArg (linearMap p) (LinearMap.congr_fun he v)).trans (map_zero (linearMap p)))
  let T := P.compactTypePairLift hC δ
  have hhighest := P.compactTypePairLift_highest hC D δ μ hδ
  obtain ⟨v, hv, hcart, hpos⟩ := hhighest
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv
    (ULift.moduleEquiv : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ)).symm
  have hdom := C.compactHighest_coroot_nonneg T.action μ hv hcart hpos
  have hsource := C.prescribedTopClass_bijective_of_gradingBound S μ lam hdom hlam hq τ ξ hτ hshift hS
  constructor
  · have htarget := C.prescribedTopClass_bijective_of_gradingBound I μ lam hdom hlam hq τ ξ hτ hshift hI
    intro f g h
    have hf := hsource.2 f
    have hg := hsource.2 g
    obtain ⟨z, hz⟩ := hf
    obtain ⟨w, hw⟩ := hg
    have hzw : z = w := by
      apply Q.mapTopNilradicalMultiplicityCycles_injective hB i hi
      apply htarget.1
      exact (C.topClass_natural i τ z).trans ((congrArg (cohomMap i τ) hz).trans
        (h.trans ((congrArg (cohomMap i τ) hw).symm.trans (C.topClass_natural i τ w).symm)))
    exact hz.symm.trans ((congrArg (topClass S τ) hzw).trans hw)
  · have htarget := C.prescribedTopClass_bijective_of_gradingBound X μ lam hdom hlam hq τ ξ hτ hshift hX
    have hcycle := C.exists_prescribedTopCycle_surviving_quotient p hp δ μ hδ hocc τ ξ hτ hshift
    obtain ⟨z, hz⟩ := hcycle
    refine ⟨(topClass S τ) z, fun he ↦ hz (htarget.1 ?_)⟩
    exact (C.topClass_natural p τ z).trans (he.trans (map_zero (topClass X τ)).symm)

private theorem leviMultiplicityEquiv_of_fullSubquotient
    (τ : LeviCompactType B) (M L : Representations.{u} Q.leviPair)
    (hsub : Representations.IsSubquotient L M)
    (hfin : letI := τ.action; letI := M.coaction
      Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) M.V))
    (hfull : letI := τ.action; letI := M.coaction; letI := L.coaction
      Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) M.V) =
        Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) L.V)) :
    letI := τ.action; letI := M.coaction; letI := L.coaction
    ∃ e : Hom ℂ B (Fin τ.dim → ℂ) M.V ≃ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) L.V,
      ∀ a : fixedEnvelopingSubalgebra Q.leviPair.adjoint Q.levi_preservesBracket, ∀ f,
        e (fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket hB M a f) =
          fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket hB L a (e f) := by
  letI := τ.action
  letI := M.coaction
  letI := L.coaction
  letI : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) M.V) := hfin
  obtain ⟨W, i, p, hi, hp⟩ := hsub
  letI := W.coaction
  letI : AddCommGroup (Hom ℂ B (Fin τ.dim → ℂ) M.V) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (Hom ℂ B (Fin τ.dim → ℂ) W.V) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (Hom ℂ B (Fin τ.dim → ℂ) L.V) := Module.addCommMonoidToAddCommGroup ℂ
  let j := postcompose (U := Fin τ.dim → ℂ) (toComoduleHom (morphism_intertwines i))
  let q := postcompose (U := Fin τ.dim → ℂ) (toComoduleHom (morphism_intertwines p))
  have hj : Function.Injective j := postcompose_injective _ hi
  have hq : Function.Surjective q := postcompose_surjective C.levi_isLinearlyReductive _ hp
  letI : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) W.V) :=
    FiniteDimensional.of_injective j hj
  letI : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) L.V) :=
    Module.Finite.of_surjective q hq
  have hle := LinearMap.finrank_le_finrank_of_injective hj
  have hge := LinearMap.finrank_le_finrank_of_surjective hq
  have hrank := le_antisymm hle ((le_of_eq hfull).trans hge)
  let liftEquiv := LinearEquiv.ofBijective j ⟨hj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hj⟩
  let F := LinearEquiv.ofBijective q
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hrank.trans hfull)).mpr hq, hq⟩
  refine ⟨liftEquiv.symm.trans F, fun a f ↦ ?_⟩
  obtain ⟨z, rfl⟩ := liftEquiv.surjective f
  have hj' := fixedEnveloping_compactHomEnd_postcompose τ.action Q.levi_preservesBracket hB i a z
  have hq' := fixedEnveloping_compactHomEnd_postcompose τ.action Q.levi_preservesBracket hB p a z
  change F (liftEquiv.symm (fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket hB M a
    (liftEquiv z))) = fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket hB L a
      (F (liftEquiv.symm (liftEquiv z)))
  rw [← show liftEquiv (fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket hB W a z) =
      fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket hB M a (liftEquiv z) from hj',
      liftEquiv.symm_apply_apply, liftEquiv.symm_apply_apply]
  exact hq'

/-- Full multiplicity in the transverse cohomology of the induced module
is sufficient for transport through any selected realization. The
prescribed compact type must occur in the selected quotient. -/
theorem selected_nilradicalSubquotient_transfer_of_full_inducedCohomology
    {I S X : Representations.{u} P.pairCoordinates} (i : S ⟶ I) (p : S ⟶ X)
    (hi : Function.Injective (linearMap i)) (hp : Function.Surjective (linearMap p))
    (δ : CompactType A₀) (μ «λ» : C.Weight) (hδ : D.IsHighestWeight δ μ)
    (hocc : δ.Occurs X.coaction) («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (hI : ∀ (σ : CompactType A₀) γ, σ.Occurs I.coaction →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re ≤ (γ C.compactGrading).re)
    (L : Representations.{u} Q.leviPair) (hL : L.IsIrreducible) (hτL : τ.Occurs L.coaction)
    (hsub : Representations.IsSubquotient L (H I))
    (hfin : letI := τ.action; letI := (H I).coaction
      Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) (H I).V))
    (hfull : letI := τ.action; letI := (H I).coaction; letI := L.coaction
      Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) (H I).V) =
        Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) L.V)) :
    Representations.IsSubquotient L (H X) := by
  letI := τ.action
  letI := L.coaction
  letI := (H S).coaction
  letI := (H I).coaction
  letI := (H X).coaction
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Q.compactLeviTangent_finiteDimensional
  let U := Fin τ.dim → ℂ
  let j := Q.mapNilradicalCohomology hB i (0 + R)
  let q := Q.mapNilradicalCohomology hB p (0 + R)
  let j₀ := postcompose (U := U) (toComoduleHom (morphism_intertwines j))
  let q₀ := postcompose (U := U) (toComoduleHom (morphism_intertwines q))
  have hmaps := C.selected_nilradicalMultiplicity_maps_of_gradingBound i p hi hp
    δ μ «λ» hδ hocc «hλ» hq τ ξ hτ hshift hI
  obtain ⟨hj, hqn⟩ := hmaps
  have htransport := C.leviMultiplicityEquiv_of_fullSubquotient τ (H I) L hsub hfin hfull
  obtain ⟨e, he⟩ := htransport
  letI : Module.Finite ℂ (Hom ℂ B U (H I).V) := hfin
  letI : Module.Finite ℂ (Hom ℂ B U L.V) := Module.Finite.of_surjective e.toLinearMap e.surjective
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition hB C.levi_isLinearlyReductive
  let E := e.toLinearMap.comp j₀
  have hE : Function.Injective E := e.injective.comp hj
  letI : AddCommGroup (Hom ℂ B U (H S).V) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (Hom ℂ B U (H X).V) := Module.addCommMonoidToAddCommGroup ℂ
  have htransportMaps := multiplicityMaps_bijective_of_invariant_cycle_quotient
    τ.action Q.levi_preservesBracket hB L Eₗ C.leviConnected hL
    (inferInstance : Module.Finite ℂ (Hom ℂ B U L.V)) τ.simple.2
    (fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket hB (H S))
    (fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket hB (H X))
    E hE q₀ hqn
    (fun a x ↦ (congrArg e
      (fixedEnveloping_compactHomEnd_postcompose τ.action Q.levi_preservesBracket hB j a x)).trans
        (he a (j₀ x)))
    (fun a x ↦ fixedEnveloping_compactHomEnd_postcompose τ.action Q.levi_preservesBracket hB q a x)
  obtain ⟨hjs, hqi⟩ := htransportMaps
  have hjs' : Function.Surjective j₀ := by
    intro f
    obtain ⟨z, hz⟩ := hjs (e f)
    exact ⟨z, e.injective hz⟩
  obtain ⟨f, hf⟩ := hτL
  exact hsub.transfer_of_multiplicity_maps C.levi_isLinearlyReductive j q hjs' hqi hL
    ⟨f, fun hz ↦ hf (congrArg Hom.toLinearMap hz)⟩

end ClassicalFPP.BottomLayerCartan
