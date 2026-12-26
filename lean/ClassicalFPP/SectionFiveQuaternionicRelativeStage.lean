import ClassicalFPP.SectionFiveQuaternionicFamilyTransport
import ClassicalFPP.SectionFiveQuaternionicFamilyParabolic
import ClassicalFPP.CorestrictionTensor
import ClassicalFPP.SectionFiveExchangeHighestCasimir
import ClassicalFPP.SectionFiveQuaternionicMovingReference
import ClassicalFPP.SectionFiveQuaternionicOrdinaryTensorFactorAction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFiniteMultiplicity
import ClassicalFPP.SectionFiveQuaternionicCompactRealPair
import ClassicalFPP.SectionFiveExchangeReverseFibre
import ClassicalFPP.SectionFiveExchangeLowestFrobenius
import ClassicalFPP.SectionFiveExchangeOrderedCasimir
import ClassicalFPP.SectionFiveQuaternionicEndLineCorrection
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation
import ClassicalFPP.SectionFiveQuaternionicProposition52
import ClassicalFPP.SectionFiveQuaternionicMovingActionCore
import ClassicalFPP.SectionThreeAlgebraicDeformation
import ClassicalFPP.SectionThreeSelectedQuotientForm
import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLevi
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactPointSeparation
import ClassicalFPP.SectionFiveQuaternionicOrdinaryMatrixTrace
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientInduction
import ClassicalFPP.SectionFiveExchangeSignedDegree
import ClassicalFPP.SectionFiveExchangeComplementCartan
import ClassicalFPP.SectionFiveExchangeAmbientCore
import ClassicalFPP.SectionFiveQuaternionicFirstEndCore
import ClassicalFPP.SectionFiveQuaternionicEndFrobeniusTypes
import ClassicalFPP.SectionFiveQuaternionicDefiningIrreducible
import ClassicalFPP.SectionFiveQuaternionicCompactFactorPoints
import ClassicalFPP.SectionFiveQuaternionicCompactness
import ClassicalFPP.SectionFiveQuaternionicProductDecompositionAllRanks
import ClassicalFPP.SectionFiveQuaternionicFactorHighestAllRanks
import ClassicalFPP.SectionFiveQuaternionicFrobeniusDetectingFactor
import ClassicalFPP.SectionFiveQuaternionicOrdinarySymplecticAction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProductIntertwiners
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRestriction
import ClassicalFPP.SectionFiveQuaternionicUntwistedHighestLift
import ClassicalFPP.SectionFiveQuaternionicLocalFrobeniusRestriction
import ClassicalFPP.SectionFiveQuaternionicDetectedLocalTypes
import ClassicalFPP.RationalKillingFixed
import ClassicalFPP.RationalCompactGKModule
import TauCeti.Algebra.Lie.Sl2.Classification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylWeightMultiplicity
import ClassicalFPP.SymplecticFiniteDiagonalKilling
import ClassicalFPP.SectionFourLemma47ParabolicTangent
import ClassicalFPP.OrdinaryInductionKernelTrace
import ClassicalFPP.OrdinaryInductionStages
import ClassicalFPP.SectionFourContentStagesRelativeData
import ClassicalFPP.SectionFourFilteredDeterminant
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourSplitFlagCrossings
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Group.End
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Module
import ClassicalFPP.TensorColinearFactor
import ClassicalFPP.SectionFiveInductionMultiplicity
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj BigOperators Quaternion DirectSum

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  TauCeti.GeneralLinear.coordinateHopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))


set_option maxHeartbeats 700000 in
/-- The coarse Levi projection maps the fine parabolic onto the
relative parabolic. Its kernel already lies in the fine parabolic. -/
private theorem exists_relative_projection
    {g : Type} [LieRing g] [LieAlgebra ℂ g] {D C L : LieSubalgebra ℂ g}
    (inc : D ≤ C) (S : LieSubalgebra ℂ L)
    (p : C →ₗ⁅ℂ⁆ L)
    (hS : ∀ x : L, x ∈ S ↔ x.val ∈ D)
    (hp : ∀ y : C, (p y).val ∈ D ↔ y.val ∈ D) :
    let a := LieSubalgebra.inclusion inc
    ∃ b : D →ₗ⁅ℂ⁆ S,
      (∀ y, (b y).val = p (a y)) ∧
      ∀ y : C, p y = 0 → ∃ x : D, a x = y := by
  intro a
  let q := p.comp a
  have h (y : D) : q y ∈ S := (hS _).mpr ((hp (a y)).mpr y.property)
  let b : D →ₗ⁅ℂ⁆ S :=
    { toFun y := ⟨q y, h y⟩
      map_add' y z := Subtype.ext (q.map_add y z)
      map_smul' r y := Subtype.ext (q.map_smul r y)
      map_lie' := fun {y z} ↦ Subtype.ext (q.map_lie y z) }
  refine ⟨b, fun _ ↦ rfl, ?_⟩
  intro y hy
  have hmem : y.val ∈ D := (hp y).mp (by rw [hy]; exact D.zero_mem)
  exact ⟨⟨y.val, hmem⟩, Subtype.ext rfl⟩

set_option maxHeartbeats 2000000 in
/-- In a split sequence of compatible Levi projections the kernels form a
split exact sequence of vector spaces. Applying Section 4 to their adjoint
actions gives the additivity of the ordinary half-density. -/
private theorem halfDensity_of_nested_projections
    {A B C g h l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieRing h] [LieAlgebra ℂ h] [FiniteDimensional ℂ h] [LieRing l] [LieAlgebra ℂ l]
    {P : PairCoordinates A g} {Q : PairCoordinates B h} {K : PairCoordinates C l}
    (F : OrdinaryInduction.NormalizedData P K) (O : OrdinaryInduction.NormalizedData P Q)
    (I : OrdinaryInduction.NormalizedData Q K)
    (a : F.parabolicData.parabolic →ₗ⁅ℂ⁆ O.parabolicData.parabolic)
    (b : F.parabolicData.parabolic →ₗ⁅ℂ⁆ I.parabolicData.parabolic)
    (j : I.parabolicData.parabolic →ₗ⁅ℂ⁆ F.parabolicData.parabolic)
    (ha : Function.Injective a) (hb : ∀ x, (b x).val = O.parabolicData.projection (a x))
    (hj : ∀ y, b (j y) = y)
    (hp : ∀ x, I.parabolicData.projection (b x) = F.parabolicData.projection x)
    (hmem : ∀ x, O.parabolicData.projection x = 0 → ∃ v, a v = x)
    (v : F.parabolicData.parabolic) :
    F.halfDensity.differential v =
      O.halfDensity.differential (a v) + I.halfDensity.differential (b v) := by
  classical
  let U := O.parabolicData.projection.toLinearMap.ker
  let V := F.parabolicData.projection.toLinearMap.ker
  let W := I.parabolicData.projection.toLinearMap.ker
  have lift (u : U) : ∃ y : V, a y.val = u.val := by
    obtain ⟨y, hy⟩ := hmem u.val u.property
    have h : b y = 0 := Subtype.ext ((hb y).trans
      ((congrArg O.parabolicData.projection hy).trans u.property))
    exact ⟨⟨y, (hp y).symm.trans
      ((congrArg I.parabolicData.projection h).trans (map_zero _))⟩, hy⟩
  choose q hq using lift
  let i : U →ₗ[ℂ] V :=
    { toFun := q
      map_add' x y := Subtype.ext (ha ((hq (x + y)).trans
        ((congrArg₂ (· + ·) (hq x).symm (hq y).symm).trans (a.map_add _ _).symm)))
      map_smul' z x := Subtype.ext (ha ((hq (z • x)).trans
        ((congrArg (z • ·) (hq x).symm).trans (a.map_smul z _).symm))) }
  let p : V →ₗ[ℂ] W :=
    { toFun x := ⟨b x.val, (hp x.val).trans x.property⟩
      map_add' x y := Subtype.ext (b.map_add x.val y.val)
      map_smul' r x := Subtype.ext (b.map_smul r x.val) }
  let r : W →ₗ[ℂ] V :=
    { toFun y := ⟨j y.val, (hp _).symm.trans
        ((congrArg I.parabolicData.projection (hj y.val)).trans y.property)⟩
      map_add' x y := Subtype.ext (j.map_add x.val y.val)
      map_smul' c x := Subtype.ext (j.map_smul c x.val) }
  have hi : Function.Injective i := fun x y e ↦
    Subtype.ext ((hq x).symm.trans ((congrArg (fun z : V ↦ a z.val) e).trans (hq y)))
  have he : LinearMap.range i = LinearMap.ker p := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact Subtype.ext (Subtype.ext ((hb (q x).val).trans
        ((congrArg O.parabolicData.projection (hq x)).trans x.property)))
    · intro e
      have hz : O.parabolicData.projection (a y.val) = 0 :=
        (hb y.val).symm.trans (congrArg (fun w : W ↦ w.val.val) e)
      let x : U := ⟨a y.val, hz⟩
      exact ⟨x, Subtype.ext (ha (hq x))⟩
  have hr : p.comp r = LinearMap.id := LinearMap.ext fun y ↦ Subtype.ext (hj y.val)
  have ei : (F.kernelAdjoint v).comp i = i.comp (O.kernelAdjoint (a v)) := by
    refine LinearMap.ext fun x ↦ Subtype.ext (ha ?_)
    exact (a.map_lie v (q x).val).trans ((congrArg (fun z ↦ ⁅a v, z⁆) (hq x)).trans
      (hq (O.kernelAdjoint (a v) x)).symm)
  have ep : p.comp (F.kernelAdjoint v) = (I.kernelAdjoint (b v)).comp p :=
    LinearMap.ext fun x ↦ Subtype.ext (b.map_lie v x.val)
  have t := SectionFour.trace_of_split_exact i p r hi he hr
    (F.kernelAdjoint v) (O.kernelAdjoint (a v)) (I.kernelAdjoint (b v)) ei ep
  exact (F.halfDensity_eq_kernelTrace v).trans
    ((congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) t).trans
      ((mul_add _ _ _).trans (congrArg₂ (fun x y : ℂ ↦ x + y)
        (O.halfDensity_eq_kernelTrace (a v)).symm
        (I.halfDensity_eq_kernelTrace (b v)).symm)))

set_option maxHeartbeats 3000000 in
/-- Transport of the nested projection identity of Lemma 4.7 through
the given symplectic coordinates, with the ordinary half-density. -/
private theorem relative_stage_in_split_coordinates
    {A B C g J : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [Fintype J] [DecidableEq J]
    {P : PairCoordinates A g} {Lc Lf : LieSubalgebra ℂ g}
    {Kc : PairCoordinates B Lc} {Kf : PairCoordinates C Lf}
    (O : OrdinaryInduction.NormalizedData P Kc) (N : OrdinaryInduction.NormalizedData P Kf)
    (stage : OrdinaryKnappSteinCoarseStage P Lc Lf Kc Kf O N)
    (e : g ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp J ℂ) (d c : J → ℝ)
    (h : ∀ i j, OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j)
    (inc : N.parabolicData.parabolic ≤ O.parabolicData.parabolic)
    (hinc : stage.fineInclusion = LieSubalgebra.inclusion inc)
    (hL : Lc ≤ O.parabolicData.parabolic)
    (hleft : ∀ x : Lc, O.parabolicData.projection (LieSubalgebra.inclusion hL x) = x)
    (hD : ∀ v : g, v ∈ N.parabolicData.parabolic ↔
      e v ∈ SectionFour.lemma47SplitParabolicMatrixLie d)
    (hC : ∀ v : g, v ∈ O.parabolicData.parabolic ↔
      e v ∈ SectionFour.lemma47SplitParabolicMatrixLie c)
    (hfd : ∀ v : N.parabolicData.parabolic, e (N.parabolicData.projection v).val =
      (SectionFour.lemma47SplitLeviProjection d ⟨e v.val, (hD _).mp v.property⟩).val)
    (hcc : ∀ v : O.parabolicData.parabolic, e (O.parabolicData.projection v).val =
      (SectionFour.lemma47SplitLeviProjection c ⟨e v.val, (hC _).mp v.property⟩).val)
    (hspan : (N.parabolicData.parabolic.comap Lc.incl).toSubmodule ⊔
      Kc.inclusion.range.toSubmodule = ⊤) :
    let D := N.parabolicData.parabolic
    let S := stage.inner.parabolicData.parabolic
    ∃ (b : D →ₗ⁅ℂ⁆ S) (j : S →ₗ⁅ℂ⁆ D),
      S.incl.comp b = O.parabolicData.projection.comp stage.fineInclusion ∧
      stage.fineInclusion.comp j = (LieSubalgebra.inclusion hL).comp S.incl ∧
      N.parabolicData.projection = stage.inner.parabolicData.projection.comp b ∧
      (∀ v : O.parabolicData.parabolic, O.parabolicData.projection v = 0 →
        ∃ u : D, stage.fineInclusion u = v) ∧
      (∀ v : D, N.halfDensity.differential v =
        O.halfDensity.differential (stage.fineInclusion v) +
          stage.inner.halfDensity.differential (b v)) ∧
      S.toSubmodule ⊔ Kc.inclusion.range.toSubmodule = ⊤ := by
  intro D S
  let a := LieSubalgebra.inclusion inc
  have hS : S = D.comap Lc.incl := stage.inner_parabolic
  have hmem (x : Lc) : x ∈ S ↔ x.val ∈ D :=
    Iff.of_eq (congrArg (fun T : LieSubalgebra ℂ Lc ↦ x ∈ T) hS)
  let j : S →ₗ⁅ℂ⁆ D :=
    { toFun x := ⟨x.val.val, (hmem x.val).mp x.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_lie' := rfl }
  have hp (x : S) : stage.inner.parabolicData.projection x = N.parabolicData.projection (j x) :=
    Subtype.ext (stage.inner_projection x)
  have hm (y : O.parabolicData.parabolic) :
      (O.parabolicData.projection y).val ∈ D ↔ y.val ∈ D := by
    rw [hD, hcc, hD]
    exact SectionFour.lemma47SplitLeviProjection_mem_fine_iff d c h ⟨e y.val, (hC _).mp y.property⟩
  refine (exists_relative_projection inc S O.parabolicData.projection hmem hm).elim fun b hr ↦ ?_
  have hb := hr.1
  have hn (v : D) : stage.inner.parabolicData.projection (b v) = N.parabolicData.projection v := by
    refine (hp _).trans ?_
    apply Subtype.ext
    apply e.injective
    let X : SectionFour.lemma47SplitParabolicMatrixLie (S := ℂ) d :=
      ⟨e v.val, (hD _).mp v.property⟩
    let Y := LieSubalgebra.inclusion (SectionFour.lemma47SplitParabolic_le_of_signed_order d c h) X
    let Z : SectionFour.lemma47SplitParabolicMatrixLie (S := ℂ) d :=
      ⟨(SectionFour.lemma47SplitLeviProjection c Y).val,
        (SectionFour.lemma47SplitLeviProjection_mem_fine_iff d c h Y).mpr X.property⟩
    let u := j (b v)
    have he : (⟨e u.val, (hD _).mp u.property⟩ :
        SectionFour.lemma47SplitParabolicMatrixLie (S := ℂ) d) = Z :=
      Subtype.ext ((congrArg (fun y : Lc ↦ e y.val) (hb v)).trans (hcc (a v)))
    exact (hfd u).trans
      ((congrArg (fun z : SectionFour.lemma47SplitParabolicMatrixLie (S := ℂ) d ↦
        (SectionFour.lemma47SplitLeviProjection d z).val) he).trans
        ((congrArg Subtype.val (SectionFour.lemma47SplitLeviProjection_nested d c h X)).trans (hfd v).symm))
  have hs : S.toSubmodule ⊔ Kc.inclusion.range.toSubmodule = ⊤ := by
    rw [hS]
    exact hspan
  refine ⟨b, j, ?_, ?_, LieHom.ext (fun v ↦ (hn v).symm), ?_, ?_, hs⟩
  · exact LieHom.ext fun v ↦ (hb v).trans
      (congrArg O.parabolicData.projection (DFunLike.congr_fun hinc v).symm)
  · exact congrArg (fun f : D →ₗ⁅ℂ⁆ O.parabolicData.parabolic ↦ f.comp j) hinc
  · intro v hv
    exact (hr.2 v hv).elim fun u hu ↦ ⟨u, (DFunLike.congr_fun hinc u).trans hu⟩
  · intro v
    have hd := halfDensity_of_nested_projections N O stage.inner a b j
      (LieSubalgebra.inclusion_injective inc) hb
      (fun x ↦ Subtype.ext ((hb (j x)).trans (hleft x.val))) hn hr.2 v
    exact hd.trans (congrArg (fun z ↦ O.halfDensity.differential z +
      stage.inner.halfDensity.differential (b v)) (DFunLike.congr_fun hinc v).symm)

set_option maxHeartbeats 500000 in
private theorem span_in_coarse_levi {g : Type} [LieRing g] [LieAlgebra ℂ g]
    (D C L : LieSubalgebra ℂ g) (K : Submodule ℂ g) (H : Submodule ℂ L)
    (hD : D ≤ C) (hL : L ≤ C) (hs : D.toSubmodule ⊔ K = ⊤)
    (hK : ∀ z : g, z ∈ K → z ∈ C → ∃ w : L, w ∈ H ∧ w.val = z) :
    (D.comap L.incl).toSubmodule ⊔ H = ⊤ := by
  apply top_unique
  intro v _
  have hv : v.val ∈ D.toSubmodule ⊔ K := hs ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv
  have hc : z ∈ C := by
    rw [show z = v.val - y from eq_sub_of_add_eq (by simpa only [add_comm] using hyz)]
    exact C.sub_mem (hL v.property) (hD hy)
  obtain ⟨w, hw, he⟩ := hK z hz hc
  have hyl : y ∈ L := by
    rw [show y = v.val - z from eq_sub_of_add_eq hyz, ← he]
    exact L.sub_mem v.property w.property
  refine Submodule.mem_sup.mpr ⟨⟨y, hyl⟩, hy, w, hw, ?_⟩
  exact Subtype.ext ((congrArg (fun u : g ↦ y + u) he).trans hyz)


set_option maxHeartbeats 30000000 in
/-- For a nonnegative monotone exponent, the fine parabolic induces a
relative parabolic in its Levi. The projections commute, the half-densities
add, and the relative parabolic and the compact Lie algebra span the Levi. -/
theorem quaternionicOrdinary_exists_relative_stage (s m : ℕ) (c : Fin s → ℝ)
    (hpos : (∀ i, 0 ≤ c i) ∧ Monotone c) :
    let g₀ := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))
    let g := ℂ ⊗[ℝ] g₀
    let A₀ := Fin m ⊕ (Fin s ⊕ Fin s)
    let weights := quaternionicOrdinaryCanonicalSplitWeights s m
    let w := quaternionicOrdinaryCanonicalSplitEigenvalues s m
    let Φ := (quaternionicSymplecticComplexification
      (signaturePlaneSign (Fin (s + m)) (Fin s)) (signaturePlaneSign_square _ _)).trans
        (quaternionicOrdinaryCanonicalLieEquiv s m)
    let H (d : Fin s → ℝ) : g :=
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
    (∀ (d : Fin s → ℝ) (v : g),
        v ∈ quaternionicResidualOrdinaryParabolic s m d ↔
          Φ v ∈ SectionFour.lemma47SplitParabolicMatrixLie (weights d)) →
    (∀ (d : Fin s → ℝ)
        (v : quaternionicResidualOrdinaryParabolic s m d) (i j : A₀ ⊕ A₀),
        (Φ (quaternionicResidualOrdinaryLeviProjection s m d v).val).val i j =
          if w d i = w d j then (Φ v.val).val i j else 0) →
    (∀ (inc : quaternionicResidualOrdinaryParabolic s m (quaternionicResidualRegularParameters s) ≤
        quaternionicResidualOrdinaryParabolic s m c),
      (∀ i j : A₀ ⊕ A₀, w (quaternionicResidualRegularParameters s) i =
        w (quaternionicResidualRegularParameters s) j → w c i = w c j) →
      ∃ stage : QuaternionicOrdinaryCoarseStage s m c,
        stage.fineInclusion = LieSubalgebra.inclusion inc) →
    let d₀ := quaternionicResidualRegularParameters s
    let Lc := quaternionicResidualOrdinaryLevi s m c
    let Df := quaternionicResidualOrdinaryParabolic s m d₀
    let Nc := quaternionicResidualOrdinaryNormalizedData s m c
    let Nf := quaternionicResidualOrdinaryNormalizedData s m d₀
    let outerSection : Lc →ₗ⁅ℂ⁆ quaternionicResidualOrdinaryParabolic s m c :=
      LieSubalgebra.inclusion (adjointCentralizer_le_nonnegative (H c))
    ∃ stage : QuaternionicOrdinaryCoarseStage s m c,
      let S := stage.inner.parabolicData.parabolic
      ∃ (b : Df →ₗ⁅ℂ⁆ S) (j : S →ₗ⁅ℂ⁆ Df),
        S.incl.comp b = Nc.parabolicData.projection.comp stage.fineInclusion ∧
        stage.fineInclusion.comp j = outerSection.comp S.incl ∧
        Nf.parabolicData.projection = stage.inner.parabolicData.projection.comp b ∧
        (∀ v : quaternionicResidualOrdinaryParabolic s m c,
          Nc.parabolicData.projection v = 0 → ∃ u : Df, stage.fineInclusion u = v) ∧
        (∀ v : Df, Nf.halfDensity.differential v =
          Nc.halfDensity.differential (stage.fineInclusion v) +
            stage.inner.halfDensity.differential (b v)) ∧
        S.toSubmodule ⊔ (quaternionicResidualOrdinaryLeviPair s m c).inclusion.range.toSubmodule = ⊤ := by
  classical
  intro g₀ g A₀ weights w Φ H
  intro hParabolicCoordinates hProjectionEntry hInnerStage
  have hProjectionCoordinates (d : Fin s → ℝ)
      (v : quaternionicResidualOrdinaryParabolic s m d) :
      Φ (quaternionicResidualOrdinaryLeviProjection s m d v).val =
        (SectionFour.lemma47SplitLeviProjection (weights d)
          ⟨Φ v.val, (hParabolicCoordinates d v.val).mp v.property⟩).val := by
    apply Subtype.ext
    ext i j
    exact hProjectionEntry d v i j
  have hNonnegative := hpos.1
  have hMonotone := hpos.2
  let d₀ := quaternionicResidualRegularParameters s
  have hIndexOrder {i j : Fin s} (hij : c i < c j) : d₀ i < d₀ j := by
    have hi : i < j := lt_of_not_ge (fun hji ↦ (not_le_of_gt hij) (hMonotone hji))
    change (i.val : ℝ) + 1 < (j.val : ℝ) + 1
    exact (add_lt_add_iff_right (1 : ℝ)).mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hi))
  have hBaseNonnegative (i : A₀) : 0 ≤ weights c i := by
    rcases i with z | (i | i)
    · exact le_rfl
    · exact hNonnegative i
    · exact hNonnegative i
  have hFineNonnegative (i : A₀) : 0 ≤ weights d₀ i := by
    rcases i with z | (i | i)
    · exact le_rfl
    · exact le_of_lt (quaternionicResidualRegularParameters_positive s i)
    · exact le_of_lt (quaternionicResidualRegularParameters_positive s i)
  have hBaseZero (i : A₀) (hi : weights d₀ i = 0) : weights c i = 0 := by
    rcases i with z | (i | i)
    · rfl
    · exact False.elim ((ne_of_gt (quaternionicResidualRegularParameters_positive s i)) hi)
    · exact False.elim ((ne_of_gt (quaternionicResidualRegularParameters_positive s i)) hi)
  have hBaseOrder (i j : A₀) (hij : weights c i < weights c j) :
      weights d₀ i < weights d₀ j := by
    rcases i with z | (i | i) <;> rcases j with z' | (j | j)
    all_goals change _ < _ at hij ⊢
    all_goals first
      | exact False.elim ((lt_irrefl (0 : ℝ)) hij)
      | exact hIndexOrder hij
      | exact quaternionicResidualRegularParameters_positive s j
      | exact False.elim ((not_lt_of_ge (hNonnegative i)) hij)
  have hSignedOrder (i j : A₀ ⊕ A₀) (hij : w c i < w c j) :
      w d₀ i < w d₀ j := by
    rcases i with i | i <;> rcases j with j | j
    · exact hBaseOrder i j hij
    · change weights c i < -weights c j at hij
      linarith [hBaseNonnegative i, hBaseNonnegative j]
    · change -weights c i < weights c j at hij
      change -weights d₀ i < weights d₀ j
      have hi := hFineNonnegative i
      have hj := hFineNonnegative j
      by_contra hn
      have hiz : weights d₀ i = 0 := by linarith
      have hjz : weights d₀ j = 0 := by linarith
      rw [hBaseZero i hiz, hBaseZero j hjz] at hij
      linarith
    · exact neg_lt_neg (hBaseOrder j i (neg_lt_neg_iff.mp hij))
  have hSameFineBlock (i j : A₀ ⊕ A₀) (hij : w d₀ i = w d₀ j) :
      w c i = w c j := by
    apply le_antisymm
    · exact le_of_not_gt (fun h ↦ (ne_of_gt (hSignedOrder j i h)) hij)
    · exact le_of_not_gt (fun h ↦ (ne_of_lt (hSignedOrder i j h)) hij)
  have hFineLeCoarse :
      quaternionicResidualOrdinaryParabolic s m d₀ ≤
        quaternionicResidualOrdinaryParabolic s m c := by
    intro v hv
    apply (hParabolicCoordinates c v).mpr
    exact SectionFour.lemma47SplitParabolic_le_of_signed_order
      (weights d₀) (weights c) hSignedOrder ((hParabolicCoordinates d₀ v).mp hv)
  let Lc := quaternionicResidualOrdinaryLevi s m c
  let Kc := quaternionicResidualOrdinaryLeviPair s m c
  let Df := quaternionicResidualOrdinaryParabolic s m d₀
  let Dc := quaternionicResidualOrdinaryParabolic s m c
  let originalPair := originalQuaternionicSymplecticCartanPair (s + m) s
  let coarseAmbient := quaternionicLieCentralizerAmbientPair (s + m) s (H c)
  have hL : Lc ≤ Dc := adjointCentralizer_le_nonnegative (H c)
  have hsp : (Df.comap Lc.incl).toSubmodule ⊔ Kc.inclusion.range.toSubmodule = ⊤ := by
    refine span_in_coarse_levi Df Dc Lc originalPair.inclusion.range.toSubmodule
      Kc.inclusion.range.toSubmodule hFineLeCoarse hL ?_ ?_
    · rw [originalPair.range_eq_fixed]
      exact quaternionicResidualOrdinaryParabolic_compact_sum s m d₀
    · intro z hz hzp
      have hzt : z ∈ coarseAmbient.inclusion.range := by
        rw [quaternionicResidualOrdinaryCompactTangent_range s m c]
        exact ⟨hz, hzp⟩
      exact hzt.elim fun D hD ↦ ⟨Kc.inclusion D, ⟨D, rfl⟩, hD⟩
  refine (hInnerStage hFineLeCoarse hSameFineBlock).elim fun stage hinc ↦ ?_
  refine ⟨stage, ?_⟩
  exact relative_stage_in_split_coordinates
    (Lc := Lc) (Lf := quaternionicResidualOrdinaryLevi s m d₀)
    (quaternionicResidualOrdinaryNormalizedData s m c)
    (quaternionicResidualOrdinaryNormalizedData s m d₀) stage Φ
    (weights d₀) (weights c) hSignedOrder hFineLeCoarse hinc hL
    (quaternionicResidualOrdinaryLeviProjection_left s m c)
    (hParabolicCoordinates d₀) (hParabolicCoordinates c)
    (hProjectionCoordinates d₀) (hProjectionCoordinates c) hsp

end ClassicalFPP.SectionFive
