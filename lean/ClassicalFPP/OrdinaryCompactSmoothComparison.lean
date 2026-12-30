import ClassicalFPP.OrdinaryCompactFixedFibre
import ClassicalFPP.SmoothLocallyFiniteFrobenius
import ClassicalFPP.RationalSmoothLocallyFinite
import ClassicalFPP.CompactInductionMaps
import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Comparison of algebraic and smooth compact Frobenius reciprocity. -/

noncomputable section

open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
  ClassicalFPP.CompactSections Langlands.RealCoveringGroups Representation WithConv
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.OrdinaryInduction

private local instance realModule (U : Type*) [AddCommGroup U] [Module ℂ U] : Module ℝ U :=
  Module.restrictScalars ℝ ℂ U

private local instance realScalarTower (U : Type*) [AddCommGroup U] [Module ℂ U] :
    IsScalarTower ℝ ℂ U := IsScalarTower.restrictScalars ℝ ℂ U

universe u

variable {A B : Type u} {K C E H U F : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B]
  [Group K] [Group C] [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup F] [Module ℂ F]

/-- Rational compact coefficient maps give exactly the multiplicity
maps into smooth locally finite compact induction. The identification
preserves evaluation at the identity and uses only separation by the
real points of the inducing compact group. -/
theorem exists_smoothCompactMultiplicityEquiv
    (I : ModelWithCorners ℝ E H) (i : C →* K) (a : A →ₐc[ℂ] B)
    (ε : K →* WithConv (A →ₐ[ℂ] ℂ)) (η : C →* WithConv (B →ₐ[ℂ] ℂ))
    (hcompat : ∀ k, (ε (i k)).ofConv = (η k).ofConv.comp a.toAlgHom)
    (hη : SeparatingPointFamily fun k ↦ (η k).ofConv)
    (c : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ B F)
    (hU : Module.Finite ℂ U)
    (hμ : IsSmoothFiniteRepresentation (I := I) hU ((pointRepresentation c).comp ε)) :
    let c₀ := corestrictRationalComodule a.toCoalgHom c
    letI := c₀
    letI := d
    let μ : Representation ℂ K U := (pointRepresentation c).comp ε
    let σ : Representation ℂ C F := (pointRepresentation d).comp η
    ∃ e : TauCeti.Comodule.Hom ℂ B U F ≃ₗ[ℂ]
        μ.IntertwiningMap (smoothLocallyFinitePart I (coind i σ)).toRepresentation,
      ∀ φ u, (e φ u).val.val 1 = φ u := by
  intro c₀ μ σ
  let _ := c₀
  let _ := d
  let μ₀ : Representation ℂ C U := (pointRepresentation c₀).comp η
  have hμ₀ : μ₀ = μ.comp i := by
    apply MonoidHom.ext
    intro k
    apply LinearMap.ext
    intro x
    change atPoint (η k).ofConv (corestrictRationalComodule a.toCoalgHom c) x =
      atPoint (ε (i k)).ofConv c x
    have h := pairCoordinate_corestrict_atPoint (B := A) (C := B) a c (η k).ofConv x
    exact h.trans (congrArg (fun p : A →ₐ[ℂ] ℂ ↦ atPoint p c x) (hcompat k).symm)
  let R : μ₀.IntertwiningMap σ ≃ₗ[ℂ] IntertwiningMap (μ.comp i) σ :=
    { toFun := fun f ↦ ⟨f.toLinearMap, fun k ↦ by rw [← hμ₀]; exact f.isIntertwining' k⟩
      invFun := fun f ↦ ⟨f.toLinearMap, fun k ↦ by rw [hμ₀]; exact f.isIntertwining' k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e₀ := restrictionHomEquiv η hη c₀ d
  let e₁ := smoothLocallyFiniteFrobenius I i μ σ hU hμ
  refine ⟨e₀.trans (R.trans e₁.symm), ?_⟩
  intro φ u
  change (e₁.symm (R (e₀ φ)) u).val.val 1 = φ u
  rw [← smoothLocallyFiniteFrobenius_apply I i μ σ hU hμ, LinearEquiv.apply_symm_apply]
  rfl

end ClassicalFPP.OrdinaryInduction

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
  {K C E H : Type*} [Group K] [Group C] [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H K]
  {U : Type u} [AddCommGroup U] [Module ℂ U]

/-- If the normalized algebraic induction satisfies compact Frobenius
reciprocity, its multiplicity space identifies with that of smooth
compact induction of the same coefficient. The two evaluations agree. -/
theorem exists_parameterSmoothCompactMultiplicityEquiv
    (I : ModelWithCorners ℝ E H) (i : C →* K)
    (ε : K →* WithConv (A →ₐ[ℂ] ℂ)) (η : C →* WithConv (B →ₐ[ℂ] ℂ))
    (hcompat : ∀ k, (ε (i k)).ofConv =
      (η k).ofConv.comp N.parabolicData.compact.coordinate.toAlgHom)
    (hη : SeparatingPointFamily fun k ↦ (η k).ofConv)
    (c : TauCeti.Comodule ℂ A U) (hU : Module.Finite ℂ U)
    (hμ : IsSmoothFiniteRepresentation (I := I) hU ((pointRepresentation c).comp ε))
    (hχ : (χ.value : B) = 1)
    (hF : Function.Bijective (N.parameterEvaluationCompactHom hP χ Z c)) :
    let S := ((N.parameterFunctor χ hP).obj Z)
    letI := S.coaction
    letI := c
    let μ : Representation ℂ K U := (pointRepresentation c).comp ε
    let σ : Representation ℂ C Z.V := (pointRepresentation Z.coaction).comp η
    ∃ e : TauCeti.Comodule.Hom ℂ A U S.V ≃ₗ[ℂ]
        μ.IntertwiningMap (smoothLocallyFinitePart I (coind i σ)).toRepresentation,
      ∀ f u, (e f u).val.val 1 = N.parameterEvaluation hP χ Z (f u) := by
  intro S μ σ
  let _ := S.coaction
  let _ := c
  obtain ⟨e, he⟩ := exists_smoothCompactMultiplicityEquiv I i N.parabolicData.compact.coordinate
    ε η hcompat hη c Z.coaction hU hμ
  let F := LinearEquiv.ofBijective (N.parameterEvaluationFixedFibre hP χ Z c hχ)
    (N.parameterEvaluationFixedFibre_bijective hP χ Z c hχ hF)
  refine ⟨F.trans e, fun f u ↦ (he (F f) u).trans ?_⟩
  exact N.parameterEvaluationFixedFibre_apply hP χ Z c hχ f u

set_option maxHeartbeats 2400000 in
/-- Evaluation on compact translates gives a canonical injection of ordinary
induction into smooth compact induction. It is surjective if the finite
smooth subrepresentations of the latter are rational on these points. -/
theorem exists_parameterSmoothCompactComparison
    {K₀ : Type u} [Group K₀] [TopologicalSpace K₀] [ChartedSpace H K₀]
    (I : ModelWithCorners ℝ E H) (i : C →* K₀)
    (ε : K₀ →* WithConv (A →ₐ[ℂ] ℂ)) (η : C →* WithConv (B →ₐ[ℂ] ℂ))
    (hcompat : ∀ k, (ε (i k)).ofConv =
      (η k).ofConv.comp N.parabolicData.compact.coordinate.toAlgHom)
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hη : SeparatingPointFamily fun k ↦ (η k).ofConv)
    (hsmooth : ∀ a : A, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun k ↦ (ε k).ofConv a))
    (hχ : (χ.value : B) = 1)
    (hF : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
      (d : TauCeti.Comodule ℂ A V),
      Function.Bijective (N.parameterEvaluationCompactHom hP χ Z d)) :
    let S := ((N.parameterFunctor χ hP).obj Z)
    let μ : Representation ℂ K₀ S.V := (pointRepresentation S.coaction).comp ε
    let σ : Representation ℂ C Z.V := (pointRepresentation Z.coaction).comp η
    let W := smoothLocallyFinitePart I (coind i σ)
    ∃ T : μ.IntertwiningMap W.toRepresentation,
      Function.Injective T ∧
      (∀ x k, (T x).val.val k = N.parameterEvaluation hP χ Z (μ k x)) ∧
      ((∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K₀ V)
        (hV : Module.Finite ℂ V), IsSmoothFiniteRepresentation (I := I) hV ρ →
        ∃ d : TauCeti.Comodule ℂ A V, (pointRepresentation d).comp ε = ρ) →
        Function.Surjective T) := by
  intro S μ σ W
  let _ : AddCommGroup W.toSubmodule := Submodule.addCommGroup W.toSubmodule
  let := S.coaction
  let r := N.parabolicData.compact.coordinate
  let c₀ := corestrictRationalComodule r.toCoalgHom S.coaction
  let := c₀
  let := Z.coaction
  let Φ := N.parameterEvaluationFixedFibre hP χ Z S.coaction hχ (TauCeti.Comodule.Hom.id ℂ A S.V)
  have hΦ (x : S.V) : Φ x = N.parameterEvaluation hP χ Z x :=
    N.parameterEvaluationFixedFibre_apply hP χ Z S.coaction hχ _ x
  let ev : IntertwiningMap (μ.comp i) σ :=
    ⟨Φ.toLinearMap, fun k ↦ LinearMap.ext fun x ↦ by
      have he := pairCoordinate_corestrict_atPoint (B := A) (C := B) r S.coaction (η k).ofConv x
      change Φ (atPoint (ε (i k)).ofConv S.coaction x) = atPoint (η k).ofConv Z.coaction (Φ x)
      rw [hcompat]
      exact (congrArg Φ he.symm).trans
        (atPoint_natural (η k).ofConv Φ.toLinearMap Φ.map_coact x).symm⟩
  let L := (coinducedIntertwiningEquiv i μ σ).symm ev
  let _ : Module ℝ S.V := Module.restrictScalars ℝ ℂ S.V
  let _ : IsScalarTower ℝ ℂ S.V := IsScalarTower.restrictScalars ℝ ℂ S.V
  have hμ : IsSmoothLocallyFinite (I := I) μ :=
    isSmoothLocallyFinite_of_coordinates I ε hsmooth S.coaction
  let T : μ.IntertwiningMap W.toRepresentation :=
    ⟨L.toLinearMap.codRestrict W.toSubmodule (fun x ↦
      map_mem_smoothLocallyFinitePart L (hμ x)), fun k ↦ LinearMap.ext fun x ↦
      Subtype.ext (L.isIntertwining μ _ k x)⟩
  have hT (x : S.V) (k : K₀) :
      (T x).val.val k = N.parameterEvaluation hP χ Z (μ k x) := hΦ (μ k x)
  refine ⟨T, ?_, hT, ?_⟩
  · let Q := (restrictionSubrepresentationOrderIso ε hε S.coaction).symm T.ker
    let d : TauCeti.Comodule ℂ A Q := inferInstance
    let := d
    let _ : TauCeti.Comodule ℂ B Q := TauCeti.Comodule.Corestrict r.toCoalgHom
    let f := TauCeti.Subcomodule.subtype Q
    have hf (x : Q) : N.parameterEvaluation hP χ Z (f x) = 0 := by
      have hx : f x ∈ T.ker := x.property
      have hz : T (f x) = 0 := hx
      have he := (hT (f x) 1).symm
      rw [map_one, Module.End.one_apply, hz] at he
      exact he.trans rfl
    have h0 : f = 0 := by
      apply (N.parameterEvaluationFixedFibre_bijective hP χ Z _ hχ (hF Q d)).1
      rw [map_zero]
      apply TauCeti.Comodule.Hom.ext
      intro x
      exact (N.parameterEvaluationFixedFibre_apply hP χ Z _ hχ f x).trans (hf x)
    apply (LinearMap.ker_eq_bot (f := T.toLinearMap)).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    let y : Q := ⟨x, hx⟩
    exact DFunLike.congr_fun h0 y
  · intro halg y
    obtain ⟨Q, hy, hQ, hsQ⟩ := isSmoothLocallyFinite_smoothLocallyFinitePart (I := I) _ y
    let _ : AddCommGroup Q.toSubmodule := Submodule.addCommGroup Q.toSubmodule
    obtain ⟨d, hd⟩ := halg Q.toSubmodule Q.toRepresentation hQ hsQ
    obtain ⟨F, hEval⟩ := N.exists_parameterSmoothCompactMultiplicityEquiv hP χ Z
      I i ε η hcompat hη d hQ (hd.symm ▸ hsQ) hχ (hF Q.toSubmodule d)
    let j : Q.toRepresentation.IntertwiningMap W.toRepresentation :=
      ⟨Q.toSubmodule.subtype, fun k ↦ LinearMap.ext fun _ ↦ rfl⟩
    let j' : IntertwiningMap ((pointRepresentation d).comp ε) W.toRepresentation :=
      ⟨j.toLinearMap, by rw [hd]; exact j.isIntertwining'⟩
    let f := F.symm j'
    have he (q : Q.toSubmodule) (k : K₀) :
        (T (f q)).val.val k = (j q).val.val k := by
      let v := ((pointRepresentation d).comp ε) k q
      have hnat : f v = μ k (f q) :=
        (atPoint_natural (ε k).ofConv f.toLinearMap f.map_coact q).symm
      have hFf : F f = j' := F.apply_symm_apply j'
      have hEval' : (j v).val.val 1 = N.parameterEvaluation hP χ Z (f v) :=
        (congrArg (fun g : IntertwiningMap ((pointRepresentation d).comp ε) W.toRepresentation ↦ (g v).val.val 1) hFf).symm.trans (hEval f v)
      calc
        _ = N.parameterEvaluation hP χ Z (μ k (f q)) := hT _ _
        _ = N.parameterEvaluation hP χ Z (f v) := congrArg _ hnat.symm
        _ = (j v).val.val 1 := hEval'.symm
        _ = (j q).val.val k := by
          have hv : v = Q.toRepresentation k q := DFunLike.congr_fun (DFunLike.congr_fun hd k) q
          rw [hv]
          have h := congrArg (fun z : W.toSubmodule ↦ z.val.val 1)
            (j.isIntertwining Q.toRepresentation W.toRepresentation k q)
          change (j (Q.toRepresentation k q)).val.val 1 = (j q).val.val (1 * k) at h
          simpa only [one_mul] using h
    exact ⟨f ⟨y, hy⟩, Subtype.ext (Subtype.ext (funext (he ⟨y, hy⟩)))⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData

namespace ClassicalFPP.CompactSections

variable {E H K C U V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [Group K] [TopologicalSpace K] [ChartedSpace H K] [Group C]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Under compact Frobenius reciprocity, induction of a rank-one
coefficient map acts by postcomposition on the restricted compact type. -/
theorem smoothLocallyFiniteFrobenius_compactInducedMap (I : ModelWithCorners ℝ E H) (i : C →* K)
    (μ : Representation ℂ K U) (ρ : Representation ℂ C V) (σ : Representation ℂ C W)
    (hU : Module.Finite ℂ U) (hμ : IsSmoothFiniteRepresentation (I := I) hU μ)
    (F : ρ.IntertwiningMap σ)
    (T : μ.IntertwiningMap (smoothLocallyFinitePart I (coind i ρ)).toRepresentation) :
    smoothLocallyFiniteFrobenius I i μ σ hU hμ
      ((compactInducedMap (I := I) i ρ σ F).comp T) =
      F.comp (smoothLocallyFiniteFrobenius I i μ ρ hU hμ T) := by
  ext u
  rfl

end ClassicalFPP.CompactSections
