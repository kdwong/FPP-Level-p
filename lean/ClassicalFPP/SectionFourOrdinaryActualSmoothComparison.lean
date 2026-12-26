import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.SectionFourOrdinaryActualParabolicTangent
import ClassicalFPP.SectionFourOrdinaryRealTangentSum
import ClassicalFPP.SectionFourOriginalCompactSchemeDifferential
import ClassicalFPP.OrdinarySmoothQuotientTransport
import ClassicalFPP.ParabolicCompactDerivatives
import ClassicalFPP.SectionFourOrdinaryProjectiveProductCompact
import ClassicalFPP.SectionFourOrdinarySchemeProjectiveAction
import ClassicalFPP.SectionFourOrdinaryActualCompactFactorization
import ClassicalFPP.ParabolicCompactSmoothness
import ClassicalFPP.SectionFourOrdinarySmoothCompactComparison
import ClassicalFPP.CompactCoinductionFiniteFibre

/-! Comparison on the actual smooth induced sections for the ordinary parabolic. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra Representation WithConv
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace ClassicalFPP.SectionFour

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s) (mu : Fin n → ℤ)
  (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "A" => compactSymplecticCoordinateAlgebra n
local notation "XK" => Spec (CommRingCat.of A)
local notation "chartK" => 𝓘(ℝ, Fin (realPointsDimension XK) → ℝ)
local notation "Kᵣ" => (pt ⟶ (KG).X)
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "i₀" => centralOrdinaryCompactRealInclusion hs
local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Cᵣ" => WithConv (O₀ →ₐ[ℝ] ℝ)
local notation "ε" => CompactRealPoints.pointHom A
local notation "ξ" => complexPointHom O₀
local notation "P₀" => originalSymplecticCartanPair n
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G₀" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] O₀
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

private local instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n
private local instance : Smooth (KG).X.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ A)))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))
private local instance : Smooth (XK ↘ Base) := inferInstanceAs (Smooth (KG).X.hom)
private local instance : TopologicalSpace (points ℝ XK ℝ) := realPointsTopology XK
private local instance : ChartedSpace (Fin (realPointsDimension XK) → ℝ) (points ℝ XK ℝ) :=
  realPointsChartedSpace XK

private local instance {V : Type*} [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance {V : Type*} [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

variable {r : centralSplitFunctions s hs} (F : SplitFlagSmoothScheme r.val)
local notation "PG" => (F.parabolic : Grp (Over Base))
local notation "p₀" => F.originalRealParabolicInclusion hs

private local instance : Smooth (PG).X.hom := F.parabolic_smooth
private local instance : IsAffine (PG).X.left := by
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- An identification of the finite inducing vectors with the specified
ordinary coefficient gives the compact equivalence between ordinary
induction and genuine smooth induction, with its literal evaluation on
all compact translates. -/
theorem centralOrdinary_exists_actualSmoothCompactEquiv
    (J : OrdinaryInduction.SRV.InductionGeometry (G₀) (O) (T))
    (hJ : (centralOriginalInductionGeometry s hs hpos mu hmu hlen hform).SameCompactRestrictions J)
    (Z : GKModule.{0} J.leviPair) (ν : Module.Dual ℂ (G₀).splitSpace)
    (j₀ : Cᵣ →* (pt ⟶ (PG).X)) (hcomm : ∀ z, p₀ (j₀ z) = k₀ (i₀ z))
    (hC : ∀ (a : pt ⟶ (PG).X) (u : Kᵣ), p₀ a = k₀ u → ∃ z, j₀ z = a ∧ i₀ z = u)
    (σ : Representation ℂ (pt ⟶ (PG).X) V)
    (hσ : ∀ v ∈ kFiniteVectors (σ.comp j₀), ContMDiff (Chart PG) 𝓘(ℝ, V) ∞ (fun a ↦ σ a v))
    (a : IntertwiningMap ((pointRepresentation Z.coaction).comp ξ) (σ.comp j₀))
    (ha : Function.Injective a) (hfin : ∀ w ∈ kFiniteVectors (σ.comp j₀), ∃ z, a z = w) :
    let N := J.data.outer
    let χ := J.data.outerSplit.character ν
    let S := (N.parameterFunctor χ (P₀).preservesBracket).obj Z
    let π : Representation ℂ Kᵣ S.V := (pointRepresentation S.coaction).comp ε
    let W := smoothCompactFiniteSections (IG := Chart SpG) p₀ k₀ σ
    ∃ e : Representation.Equiv π W.toRepresentation,
      ∀ z u, (e z).val.val (k₀ u) =
        a (N.parameterEvaluation (P₀).preservesBracket χ Z (π u z)) := by
  intro N χ S π W
  letI : ChartedSpace (Fin (realPointsDimension XK) → ℝ) Kᵣ := by
    change ChartedSpace (Fin (realPointsDimension XK) → ℝ) (points ℝ XK ℝ)
    exact realPointsChartedSpace XK
  have hk : ContMDiff (Chart KG) (Chart SpG) ∞ k₀ :=
    realGroupHom_smooth (originalSymplecticCompactInclusion n)
  obtain ⟨eₛ, hₛ⟩ := exists_smoothCompactFinite_restriction_of_finite_inducing (IK := chartK)
    p₀ k₀ j₀ i₀ hcomm σ hC hk hσ (F.originalRealParabolicCompact_localFactorization hs)
  obtain ⟨eₐ, hₐ⟩ := exists_smoothCompactCoinduction_equiv_of_contains_finite
    (IK := chartK) i₀ a ha hfin
  obtain ⟨f₀, hf₀, h₀⟩ := centralOrdinary_exists_smoothCompactEquiv hs hpos mu hmu hlen hform J hJ Z ν
  let e₀ := f₀.ofBijective hf₀
  refine ⟨e₀.trans (eₐ.trans eₛ.symm), ?_⟩
  intro z u
  let f := eₐ (e₀ z)
  change (eₛ.symm f).val.val (k₀ u) =
    a (N.parameterEvaluation (P₀).preservesBracket χ Z (π u z))
  calc
    _ = (eₛ (eₛ.symm f)).val.val u := (hₛ (eₛ.symm f) u).symm
    _ = f.val.val u := congrArg (fun q ↦ q.val.val u) (eₛ.apply_symm_apply f)
    _ = a ((f₀ z).val.val u) := hₐ (e₀ z) u
    _ = _ := congrArg a (h₀ z u)

section Projective

open OrdinaryInduction RealPlane

local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "Iplanes" => LinearLeviPlaneIndices Fib
local notation "L" => centralLinearLeviCoordinates s hs hpos mu hmu hlen hform
local notation "E" => symplecticMatrixPointEquiv ℝ ℝ n

/-- The normalized smooth induction from the prescribed real planes and
lines has the ordinary compact module and its prescribed evaluation.
The parabolic and its compact intersection are independent of the
continuous inducing parameter. -/
theorem centralOrdinary_exists_projectiveSmoothCompactEquiv
    (J : SRV.InductionGeometry (G₀) (O) (T))
    (hJ : (centralOriginalInductionGeometry s hs hpos mu hmu hlen hform).SameCompactRestrictions J)
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (Z : GKModule.{0} J.leviPair)
    (plane : Iplanes → (G₀).levi →ₗ⁅ℂ⁆ planeLie)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2) plane (L).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G₀).splitSpace) :
    let N := J.data.outer
    let χ := J.data.outerSplit.character ν
    let X := (N.parameterFunctor χ (P₀).preservesBracket).obj Z
    let π : Representation ℂ Kᵣ X.V := (pointRepresentation X.coaction).comp ε
    let σ := centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J r hr F S ν
    let W := smoothCompactFiniteSections (IG := Chart SpG) p₀ k₀ σ
    let a := centralOrdinaryProjectiveCompactIntertwiner hs hpos mu hmu hlen hform S R
    ∃ e : Representation.Equiv π W.toRepresentation,
      ∀ z u, (e z).val.val (k₀ u) =
        a (N.parameterEvaluation (P₀).preservesBracket χ Z (π u z)) := by
  intro N χ X π σ W a
  obtain ⟨j₀, hcomm, hC⟩ :=
    F.exists_originalOrdinaryCompactIntersection hs hpos mu hmu hlen hform J r hr
  let ρ := centralOrdinaryProjectiveCompactAction hs hpos mu hmu hlen hform S
  have hρ : σ.comp j₀ = ρ := by
    apply MonoidHom.ext
    intro z
    have hp : (F.originalParabolicRealEquiv hs (j₀ z)).val.val =
        centralOriginalOrdinaryCompactPointMatrix s hs ℝ z.ofConv := by
      rw [← F.originalRealParabolicInclusion_matrix hs, hcomm,
        centralOrdinaryCompactRealInclusion_matrix hs]
    have hν := centralOrdinarySchemeNormalizedCharacter_eq_one_at_compact hs hpos mu hmu hlen hform
      r F ν (j₀ z) (i₀ z) (hcomm z)
    change (centralOrdinarySchemeNormalizedCharacter hs hpos mu hmu hlen hform r F ν (j₀ z) : ℂ) •
      centralOrdinaryFlagProjectiveAction hs hpos mu hmu hlen hform J r hr S
        (F.originalParabolicRealEquiv hs (j₀ z)) = ρ z
    rw [hν, Units.val_one, one_smul]
    exact centralOrdinaryFlagProjectiveAction_compact hs hpos mu hmu hlen hform S J r hr _ z hp
  have hσ (v : planeProductFunctions Iplanes) (hv : v ∈ kFiniteVectors (σ.comp j₀)) :
      ContMDiff (Chart PG) 𝓘(ℝ, planeProductFunctions Iplanes) ∞ (fun p ↦ σ p v) := by
    rw [hρ] at hv
    have hv' := (centralOrdinaryProjectiveCompactFinite hs hpos mu hmu hlen hform S v).mp hv
    rw [planeProductCompactFinite_eq_span] at hv'
    exact centralOrdinarySchemeProjectiveAction_orbit_smooth hs hpos mu hmu hlen hform J r hr F S ν v hv'
  let b : IntertwiningMap ((pointRepresentation Z.coaction).comp ξ) (σ.comp j₀) :=
    ⟨a.toLinearMap, fun k ↦ by rw [hρ]; exact a.isIntertwining' k⟩
  obtain ⟨ha, hfin⟩ := centralOrdinaryProjectiveCompactIntertwiner_range hs hpos mu hmu hlen hform S R
  have hbfin (w : planeProductFunctions Iplanes) (hw : w ∈ kFiniteVectors (σ.comp j₀)) : ∃ z, b z = w := by
    rw [hρ] at hw
    exact hfin w hw
  exact centralOrdinary_exists_actualSmoothCompactEquiv hs hpos mu hmu hlen hform F J hJ Z ν
    j₀ hcomm hC σ hσ b ha hbfin

/-- The identification of the compact-finite coefficients intertwines
the normalized inducing differential on the actual real parabolic and
the ordinary inducing differential on all inducing vectors. -/
theorem centralOrdinary_projectiveInducingDifferential
    (J : SRV.InductionGeometry (G₀) (O) (T))
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (Z : GKModule.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (LinearLeviCoordinates.plane Fib _ (L)) (L).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G₀).splitSpace) (X : F.RealParabolicLie) (v : Z.V) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J r hr F X
    let P := J.data.outer.parabolicData
    let X₀ : P.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    let c := J.data.outer.halfDensity.differential X₀ + (J.data.outerSplit.character ν).differential X₀
    let a := centralOrdinaryProjectiveCompactIntertwiner hs hpos mu hmu hlen hform S R
    let σ := centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J r hr F S ν
    HasDerivAt (fun t : ℝ ↦ σ (F.parabolicRealExp (t • X)) (a v))
      (a (Z.action (P.projection X₀) v + c • v)) 0 := by
  intro Y P X₀ c a σ
  let D := Z.action (P.projection X₀) + c • LinearMap.id
  have he (u : PiTensorProduct ℂ (fun _ : Iplanes ↦ planeDiscreteCarrier)) :
      a (R.tensorEquiv u) = (planeProductStringEquiv u).val := by
    change (planeProductStringEquiv (R.tensorEquiv.symm (R.tensorEquiv u))).val = _
    rw [R.tensorEquiv.symm_apply_apply]
  have hmem : v ∈ Submodule.span ℂ (Set.range R.basis) := by
    rw [R.basis.span_eq]
    exact Submodule.mem_top
  change HasDerivAt (fun t ↦ σ (F.parabolicRealExp (t • X)) (a v)) (a (D v)) 0
  induction hmem using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨u, rfl⟩ := hv
    let w (q : Iplanes) := planeDiscreteBasis (u q).1 (u q).2
    have hw : a (R.basis u) = (planeProductStringEquiv (PiTensorProduct.tprod ℂ w)).val := by
      rw [← R.tensorEquiv_basis u]
      exact he _
    change HasDerivAt (fun t ↦ σ (F.parabolicRealExp (t • X)) (a (R.basis u)))
      (a (Z.action (P.projection X₀) (R.basis u) + c • R.basis u)) 0
    simp only [map_add, map_smul, R.action_basis_as_tensor, map_sum, he, hw]
    simpa only [add_comm] using
      (centralOrdinarySchemeProjectiveAction_exp_hasDerivAt hs hpos mu hmu hlen hform J r hr F S ν X w)
  | zero => simpa only [map_zero] using (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : planeProductFunctions Iplanes)))
  | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
  | smul z x _ hx => simpa only [map_smul] using hx.const_smul z

/-- Evaluation at the identity on an actual smooth section takes the
differentiated parabolic action to the prescribed ordinary inducing action. -/
theorem centralOrdinary_projectiveSection_parabolicEvaluation
    (J : SRV.InductionGeometry (G₀) (O) (T))
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (Z : GKModule.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (LinearLeviCoordinates.plane Fib _ (L)) (L).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G₀).splitSpace) (X : F.RealParabolicLie) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J r hr F X
    let P := J.data.outer.parabolicData
    let X₀ : P.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    let c := J.data.outer.halfDensity.differential X₀ + (J.data.outerSplit.character ν).differential X₀
    let a := centralOrdinaryProjectiveCompactIntertwiner hs hpos mu hmu hlen hform S R
    let σ := centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J r hr F S ν
    let hσ := centralOrdinarySchemeProjectiveAction_continuous hs hpos mu hmu hlen hform J r hr F S ν
    let W := smoothCompactFiniteSections (IG := Chart SpG) p₀ k₀ σ
    ∀ (f : W.toSubmodule) (v : Z.V), f.val.val 1 = a v →
      (smoothCompactFiniteSectionsLieAction (I := Chart SpG) p₀ k₀ σ hσ
        (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart PG) (J := Chart SpG) p₀ X) f).val.val 1 =
        a (Z.action (P.projection X₀) v + c • v) := by
  intro Y P X₀ c a σ hσ W f v hv
  apply smoothCompactFiniteSectionsLieAction_parabolic_eval p₀ k₀ σ
    (F.originalRealParabolicInclusion_smooth hs) hσ f X
  rw [hv]
  exact centralOrdinary_projectiveInducingDifferential hs hpos mu hmu hlen hform F J hr Z S R ν X v

/-- The ordinary induced module identifies with the actual smooth
compact-finite sections, preserving compact evaluation and the
differentiated right action. In this identification every prescribed
ordinary quotient retains its target and quotient map. -/
theorem centralOrdinary_exists_projectiveSmoothLieEquiv
    (J : SRV.InductionGeometry (G₀) (O) (T))
    (hJ : (centralOriginalInductionGeometry s hs hpos mu hmu hlen hform).SameCompactRestrictions J)
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (Z : GKModule.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (LinearLeviCoordinates.plane Fib _ (L)) (L).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G₀).splitSpace) :
    let N := J.data.outer
    let χ := J.data.outerSplit.character ν
    let X := (N.parameterFunctor χ (P₀).preservesBracket).obj Z
    let π : Representation ℂ Kᵣ X.V := (pointRepresentation X.coaction).comp ε
    let σ := centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J r hr F S ν
    let hσ := centralOrdinarySchemeProjectiveAction_continuous hs hpos mu hmu hlen hform J r hr F S ν
    let W := smoothCompactFiniteSections (IG := Chart SpG) p₀ k₀ σ
    let a := centralOrdinaryProjectiveCompactIntertwiner hs hpos mu hmu hlen hform S R
    let E₁ := complexificationLieEquiv (realSymplecticDefiningLieEquiv n)
    let Γ := (smoothCompactFiniteSectionsLieAction (I := Chart SpG) p₀ k₀ σ hσ).comp E₁.symm.toLieHom
    ∃ e : Representation.Equiv π W.toRepresentation,
      (∀ z u, (e z).val.val (k₀ u) =
        a (N.parameterEvaluation (P₀).preservesBracket χ Z (π u z))) ∧
      (∀ Y z, e (X.action Y z) = Γ Y (e z)) ∧
      ∀ (Q : GKModule (P₀).pairCoordinates) (q : X ⟶ Q),
        Function.Surjective (GKModule.linearMap q) →
        ∃ q' : W.toRepresentation.IntertwiningMap ((pointRepresentation Q.coaction).comp ε),
          Function.Surjective q' ∧ (∀ Y w, q' (Γ Y w) = Q.action Y (q' w)) ∧
            ∀ z, q' (e z) = GKModule.linearMap q z := by
  intro N χ X π σ hσ W a E₁ Γ
  obtain ⟨e, he⟩ := centralOrdinary_exists_projectiveSmoothCompactEquiv hs hpos mu hmu hlen hform
    F J hJ hr Z _ S R ν
  let E₀ := realSymplecticDefiningLieEquiv n
  let j := e.toIntertwiningMap
  let A₀ := (X.action.comp E₁.toLieHom).toLinearMap
  let D := smoothCompactFiniteSectionsLieAction (I := Chart SpG) p₀ k₀ σ hσ
  let ev := N.parameterEvaluation (P₀).preservesBracket χ Z
  let dp := LieGroups.homLieDifferential (I := Chart PG) (J := Chart SpG) p₀
  let dk := LieGroups.homLieDifferential (I := Chart KG) (J := Chart SpG) k₀
  let iP := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J r hr F
  have he₁ (z : X.V) : (j z).val.val 1 = a (ev z) := by
    simpa only [map_one, Module.End.one_apply] using he z 1
  have hp (Y : F.RealParabolicLie) (z : X.V) :
      (j (A₀ (1 ⊗ₜ[ℝ] dp Y) z)).val.val 1 = (D (1 ⊗ₜ[ℝ] dp Y) (j z)).val.val 1 := by
    let pY : N.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] (iP Y).val, (iP Y).property⟩
    have hEY : E₁ ((1 : ℂ) ⊗ₜ[ℝ] dp Y) = pY.val := by
      rw [complexificationLieEquiv_tmul]
      exact congrArg (fun t : spR ↦ (1 : ℂ) ⊗ₜ[ℝ] t)
        (F.originalRealParabolicInclusion_differential hs hpos mu hmu hlen hform J hr Y)
    change (j (X.action (E₁ ((1 : ℂ) ⊗ₜ[ℝ] dp Y)) z)).val.val 1 = _
    rw [hEY, he₁, N.parameterEvaluation_action (P₀).preservesBracket χ Z pY z]
    exact (centralOrdinary_projectiveSection_parabolicEvaluation hs hpos mu hmu hlen hform
      F J hr Z S R ν Y (j z) (ev z) (he₁ z)).symm
  have hk : ContMDiff (Chart KG) (Chart SpG) ∞ k₀ :=
    realGroupHom_smooth (originalSymplecticCompactInclusion n)
  have hπ : IsSmoothLocallyFinite (I := Chart KG) π :=
    CompactRealPoints.isSmoothLocallyFinite A X.coaction
  have hK (Y : GroupLieAlgebra (Chart KG) Kᵣ) (z : X.V) :
      j (A₀ (1 ⊗ₜ[ℝ] dk Y) z) = D (1 ⊗ₜ[ℝ] dk Y) (j z) := by
    have hEY : E₁ ((1 : ℂ) ⊗ₜ[ℝ] dk Y) = (1 : ℂ) ⊗ₜ[ℝ] originalCompactRealTangent n Y := by
      rw [complexificationLieEquiv_tmul]
      exact congrArg (fun t : spR ↦ (1 : ℂ) ⊗ₜ[ℝ] t)
        (originalSymplecticCompactInclusion_differential n Y)
    change j (X.action (E₁ ((1 : ℂ) ⊗ₜ[ℝ] dk Y)) z) = _
    rw [hEY, originalCompactRealTangent_action n X Y z]
    exact smoothCompactFiniteSectionsLieAction_compact_of_locallyFinite p₀ k₀ σ hk hσ π hπ j z Y
  have hspan (Y : GroupLieAlgebra (Chart SpG) (pt ⟶ (SpG).X)) :
      ∃ V : F.RealParabolicLie, ∃ U : GroupLieAlgebra (Chart KG) Kᵣ, dp V + dk U = Y := by
    obtain ⟨⟨V, U⟩, hv⟩ := centralOrdinaryParabolic_realTangent_sum hs hpos mu hmu hlen hform J (E₀ Y)
    refine ⟨iP.symm V, U, E₀.injective ?_⟩
    rw [map_add, F.originalRealParabolicInclusion_differential hs hpos mu hmu hlen hform J hr,
      originalSymplecticCompactInclusion_differential n]
    change (iP (iP.symm V)).val + originalCompactRealTangent n U = E₀ Y
    rw [iP.apply_symm_apply]
    exact hv
  have heval (Y : ℂ ⊗[ℝ] GroupLieAlgebra (Chart SpG) (pt ⟶ (SpG).X)) (z : X.V) :
      (j (A₀ Y z)).val.val 1 = (D Y (j z)).val.val 1 := by
    induction Y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]; rfl
    | tmul c Y =>
      obtain ⟨V, U, h⟩ := hspan Y
      rw [← h, TensorProduct.tmul_add]
      have hV := hp V z
      have hU := congrArg (fun f : W.toSubmodule ↦ f.val.val (1 : pt ⟶ (SpG).X)) (hK U z)
      rw [show c ⊗ₜ[ℝ] dp V = c • ((1 : ℂ) ⊗ₜ[ℝ] dp V) by simp [TensorProduct.smul_tmul'],
        show c ⊗ₜ[ℝ] dk U = c • ((1 : ℂ) ⊗ₜ[ℝ] dk U) by simp [TensorProduct.smul_tmul']]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      exact congrArg₂ (fun x y : planeProductFunctions Iplanes ↦ c • x + c • y) hV hU
    | add Y Y' hy hy' =>
      simp only [map_add, LinearMap.add_apply]
      exact congrArg₂ (· + ·) hy hy'
  have hcov (u : Kᵣ) (Y : ℂ ⊗[ℝ] GroupLieAlgebra (Chart SpG) (pt ⟶ (SpG).X)) (z : X.V) :
      π u (A₀ Y z) =
        A₀ (complexifiedGroupAdjoint (I := Chart SpG) k₀ u Y) (π u z) := by
    change π u (X.action (E₁ Y) z) =
      X.action (E₁ (complexifiedGroupAdjoint (I := Chart SpG) k₀ u Y)) (π u z)
    rw [originalSymplecticCompactInclusion_adjoint n]
    exact X.atPoint_action (ε u).ofConv (E₁ Y) z
  have hPK (g : pt ⟶ (SpG).X) : ∃ a : pt ⟶ (PG).X, ∃ u : Kᵣ, p₀ a * k₀ u = g := by
    obtain ⟨⟨a, u⟩, h⟩ := (F.originalRealParabolicCompact_localFactorization hs).surjective g
    exact ⟨a, u, h⟩
  have hLie (Y : g) (z : X.V) : e (X.action Y z) = Γ Y (e z) := by
    have h := smoothCompactFiniteSectionsLieAction_intertwines_of_eval p₀ k₀ σ hσ hPK π A₀ j hcov heval
      (E₁.symm Y) z
    change j (X.action (E₁ (E₁.symm Y)) z) = _ at h
    rw [E₁.apply_symm_apply] at h
    exact h
  exact ⟨e, he, hLie, fun Q q hq ↦
    prescribedQuotient_through_smoothComparison X Q ε W.toRepresentation Γ.toLinearMap e hLie q hq⟩

/-- The positive-plane inducing assertion of Lemma 4.4 realizes the
prescribed representation as a quotient of actual normalized smooth
induction at the initial parameter. The smooth quotient is the original
ordinary quotient composed with the inverse of the comparison. -/
theorem centralPlaneInducingDatum_actualSmoothQuotient
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (Y : HarishChandraAction (P₀) U) (hY : CentralPlaneInducingDatum hs hpos mu hmu hlen hform Y) :
    ∃ (J : SRV.InductionGeometry (G₀) (O) (T))
      (Z : GKModule.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := n) s))
      (ν : Module.Dual ℂ (G₀).splitSpace),
      S.card = j ∧ J.IsDominant ν ∧
      (∀ (H : (G₀).splitSpace) (H₀ : spR),
        H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (ν H).im = 0) ∧
      ∃ (r' : centralSplitFunctions s hs)
        (hr' : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r')
        (F' : SplitFlagSmoothScheme r'.val)
        (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2)
          (LinearLeviCoordinates.plane Fib _ (L)) (L).compact (centralOrdinarySubsetSign s hs S)),
        let X := J.data.ordinaryFrom Z ν
        let π := (pointRepresentation X.coaction).comp ε
        let σ := centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J r' hr' F' S ν
        let hσ := centralOrdinarySchemeProjectiveAction_continuous hs hpos mu hmu hlen hform J r' hr' F' S ν
        let p' := F'.originalRealParabolicInclusion hs
        let W := smoothCompactFiniteSections (IG := Chart SpG) p' k₀ σ
        let a := centralOrdinaryProjectiveCompactIntertwiner hs hpos mu hmu hlen hform S R
        let E₁ := complexificationLieEquiv (realSymplecticDefiningLieEquiv n)
        let Γ := (smoothCompactFiniteSectionsLieAction (I := Chart SpG) p' k₀ σ hσ).comp E₁.symm.toLieHom
        ∃ (q : X ⟶ Y.toGKModule)
          (e : Representation.Equiv π W.toRepresentation)
          (q' : W.toRepresentation.IntertwiningMap ((pointRepresentation Y.toGKModule.coaction).comp ε)),
          Function.Surjective (GKModule.linearMap q) ∧ Function.Surjective q' ∧
          (∀ z u, (e z).val.val (k₀ u) = a (J.data.outer.parameterEvaluation
            (P₀).preservesBracket (J.data.outerSplit.character ν) Z (π u z))) ∧
          (∀ V z, e (X.action V z) = Γ V (e z)) ∧
          (∀ V w, q' (Γ V w) = Y.toGKModule.action V (q' w)) ∧
          ∀ z, q' (e z) = GKModule.linearMap q z := by
  obtain ⟨J, hJ, Z, S, ν, hS, hdom, hreal, ⟨R⟩, _, q, hq⟩ := hY
  obtain ⟨r', hr', ⟨F'⟩⟩ := centralOrdinary_exists_flagSmoothScheme hs hpos mu hmu hlen hform J
  obtain ⟨e, he, hLie, hquot⟩ := centralOrdinary_exists_projectiveSmoothLieEquiv
    hs hpos mu hmu hlen hform F' J hJ hr' Z S R ν
  obtain ⟨q', hq', hq'Lie, hcompose⟩ := hquot Y.toGKModule q hq
  exact ⟨J, Z, S, ν, hS, hdom, hreal, r', hr', F', R, q, e, q', hq, hq', he, hLie, hq'Lie, hcompose⟩

end Projective

end ClassicalFPP.SectionFour
