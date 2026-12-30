import ClassicalFPP.SectionFiveQuaternionicMovingActionTensor
import ClassicalFPP.SectionFiveQuaternionicCompactRealPair

/-! The compact invariant form and symmetry of the moving direction. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (p q : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (p q : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup

private theorem movingTrace_conjugation (s m : ℕ) (I : Finset (Fin s))
    (X : ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :
    quaternionicMovingBlockTrace m I (complexificationConjugation _ X) =
      star (quaternionicMovingBlockTrace m I X) := by
  let ζ := quaternionicMovingBlockTrace m I
  have ht (c : ℂ)
      (Y : quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :
      ζ (c ⊗ₜ[ℝ] Y) = c * ζ ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      ζ.map_smul c ((1 : ℂ) ⊗ₜ[ℝ] Y)
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, star_zero]
  | add X Y hX hY => simp only [map_add, hX, hY, star_add]
  | tmul c Y =>
    have hreal : star (ζ ((1 : ℂ) ⊗ₜ[ℝ] Y)) = ζ ((1 : ℂ) ⊗ₜ[ℝ] Y) :=
      quaternionicMovingBlockTrace_star_real s m I Y
    calc
      ζ (complexificationConjugation _ (c ⊗ₜ[ℝ] Y)) =
          star c * ζ ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        simpa only [complexificationConjugation_tmul, starRingEnd_apply] using ht (star c) Y
      _ = star (c * ζ ((1 : ℂ) ⊗ₜ[ℝ] Y)) := by rw [star_mul', hreal]
      _ = star (ζ (c ⊗ₜ[ℝ] Y)) := congrArg star (ht c Y).symm

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
variable (n m : ℕ)
local notation "s" => n + 1
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "Coord" => quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
local notation "Z" μ => quaternionicResidualOrdinarySymmetricCoefficient s m μ
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  isKilling_complexification
    (L := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s)))
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m (quaternionicResidualRegularParameters s)
private local instance sourceCoordinateCommRing : CommRing A := inferInstance
private local instance sourceCoordinateAlgebra : Algebra ℂ A := inferInstance
private local instance sourceCoordinateModule : Module ℂ A := Algebra.toModule
private local instance sourceCoordinateHopf : HopfAlgebra ℂ A := inferInstance
variable (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)))
local notation "U" => (Fin δ.dim → ℂ)
private local instance sourceTypeComodule : TauCeti.Comodule ℂ A U := δ.action
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m (quaternionicResidualRegularParameters s)
local notation "χ" => quaternionicResidualOrdinaryStandardParameters s m
local notation "S" μ:max x:max => (((N).parameterFunctor (χ μ x) (P).preservesBracket).obj (Z μ))
local notation "g₀" => quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))
local notation "g" => ℂ ⊗[ℝ] g₀

section OriginalCompactReference

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open AlgebraicGeometry CategoryTheory Scheme Langlands.AlgebraicGeometry Representation MeasureTheory
open scoped Manifold ContDiff CategoryTheory.MonObj

local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "X[" r "]" => Spec (CommRingCat.of R[r])
local notation "K[" r "]" => points ℝ X[r] ℝ
local notation "J[" r "]" => 𝓘(ℝ, Fin (realPointsDimension X[r]) → ℝ)

private local instance referenceDomainGroup
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (r : Representation ℂ G V) (N₁ : Subrepresentation r) : AddCommGroup N₁.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) N₁.toSubmodule

private local instance referenceCoordinateSmooth (r : ℕ) : Algebra.Smooth ℝ R[r] :=
  quaternionicCompactRealCoordinate_smooth r
private local instance referenceSchemeSmooth (r : ℕ) : Smooth (X[r] ↘ Spec (.of ℝ)) := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ R[r])))
  exact (HasRingHomProperty.Spec_iff («P» := @Smooth)).mpr
    ((RingHom.smooth_algebraMap).mpr (referenceCoordinateSmooth r))
private local instance referencePointTopology (r : ℕ) : TopologicalSpace K[r] :=
  realPointsTopology X[r]
private local instance referencePointChart (r : ℕ) :
    ChartedSpace (Fin (realPointsDimension X[r]) → ℝ) K[r] := realPointsChartedSpace X[r]
private local instance referencePointLieGroup (r : ℕ) : LieGroup J[r] ∞ K[r] :=
  realPoints_lieGroup X[r]
private local instance referencePointTopologicalGroup (r : ℕ) : IsTopologicalGroup K[r] :=
  realPoints_isTopologicalGroup (G := X[r])
private local instance referencePointT2 (r : ℕ) : T2Space K[r] := realPoints_t2Space X[r]
private local instance referencePointCompact (r : ℕ) : CompactSpace K[r] :=
  compactSpace_quaternionicCompactRealPoints r
private local instance referencePointLocallyCompact (r : ℕ) : LocallyCompactSpace K[r] :=
  ChartedSpace.locallyCompactSpace (Fin (realPointsDimension X[r]) → ℝ) K[r]
private local instance referenceModelProductSecondCountable (r t : ℕ) :
    SecondCountableTopology
      (ModelProd (Fin (realPointsDimension X[r]) → ℝ) (Fin (realPointsDimension X[t]) → ℝ)) :=
  inferInstanceAs
    (SecondCountableTopology ((Fin (realPointsDimension X[r]) → ℝ) × (Fin (realPointsDimension X[t]) → ℝ)))
private local instance referenceProductSecondCountable (r t : ℕ) :
    SecondCountableTopology (K[r] × K[t]) :=
  ChartedSpace.secondCountable_of_sigmaCompact
    (ModelProd (Fin (realPointsDimension X[r]) → ℝ)
      (Fin (realPointsDimension X[t]) → ℝ)) _
private local instance referenceProductMeasurable (r t : ℕ) : MeasurableSpace (K[r] × K[t]) :=
  borel _
private local instance referenceProductBorel (r t : ℕ) : BorelSpace (K[r] × K[t]) := ⟨rfl⟩

local notation "K₀" => K[s + m] × K[s]
local notation "J₀" => (J[s + m]).prod J[s]
local notation "κ" => productPointHom R[s + m] R[s]
  (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s])
local notation:max "ρ" «μ»:max x:max => (pointRepresentation (S «μ» x).coaction).comp κ
local notation:max "ev" «μ»:max x:max => (N).parameterEvaluation (P).preservesBracket (χ «μ» x) (Z «μ»)

private local instance referenceComplexSmoothMul : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    rw [contMDiff_iff]
    refine ⟨continuous_mul, fun x y ↦ ?_⟩
    simp only [mfld_simps, chartAt_self_eq]
    rw [contDiffOn_univ]
    exact contDiff_mul

private theorem referenceProductPointHom_properties :
    SeparatingPointFamily (fun k : K₀ ↦ (κ k).ofConv) ∧
      ∀ a : A, ContMDiff J₀ 𝓘(ℝ, ℂ) ∞ (fun k : K₀ ↦ (κ k).ofConv a) := by
  have hSpec (r : ℕ) : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ R[r]))) :=
    referenceSchemeSmooth r
  let := hSpec (s + m)
  let := hSpec s
  refine ⟨(quaternionicCompactPair_real_points (s + m) s).1, ?_⟩
  intro a
  obtain ⟨t, rfl⟩ := (productCoordinateTensorEquiv R[s + m] R[s]).surjective a
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using
      (contMDiff_const : ContMDiff J₀ 𝓘(ℝ, ℂ) ∞ (fun _ : K₀ ↦ (0 : ℂ)))
  | add t u ht hu =>
    apply (ht.add hu).congr
    intro k
    simp only [map_add, Pi.add_apply]
  | tmul a b =>
    apply (((CompactRealPoints.contMDiff_evaluation R[s + m] a).comp contMDiff_fst).mul
      ((CompactRealPoints.contMDiff_evaluation R[s] b).comp contMDiff_snd)).congr
    intro k
    exact (productPointHom_tmul R[s + m] R[s] (CompactRealPoints.pointHom R[s + m])
      (CompactRealPoints.pointHom R[s]) k.1 k.2 a b)

/-- The original normalized standard module has a constructed positive
reference form on its original real compact product. The displayed Haar
formula uses its original induction evaluation and a constructed positive
form on its actual finite-dimensional inducing coefficient. -/
theorem quaternionicResidualOrdinaryStandard_exists_compactReference
    («μ» : Weight s) (x : Fin s → ℝ) :
    ∃ (b : (Z «μ»).V →ₗ⋆[ℂ] (Z «μ»).V →ₗ[ℂ] ℂ)
      (B : (S «μ» x).V →ₗ⋆[ℂ] (S «μ» x).V →ₗ[ℂ] ℂ),
      b.IsSymm ∧ (∀ z ≠ 0, 0 < (b z z).re) ∧
      B.IsSymm ∧ (∀ v ≠ 0, 0 < (B v v).re) ∧
      (∀ k : K₀, ∀ v w, B (ρ «μ» x k v) (ρ «μ» x k w) = B v w) ∧
      ∀ v w, B v w = ∫ k : K₀,
        b (ev «μ» x (ρ «μ» x k v)) (ev «μ» x (ρ «μ» x k w)) ∂Measure.haar := by
  classical
  let : Module.Finite ℂ (Z «μ»).V := quaternionicResidualOrdinarySymmetricCoefficient_finite s m «μ»
  let e := (Module.finBasis ℂ (Z «μ»).V).equivFun
  let b := ((finiteCoordinateHermitianForm (Fin (Module.finrank ℂ (Z «μ»).V))).comp
    e.toLinearMap).compl₂ e.toLinearMap
  have hb : b.IsSymm :=
    ⟨fun v w ↦ (finiteCoordinateHermitianForm_symm _).eq (e v) (e w)⟩
  have hp : ∀ z ≠ 0, 0 < (b z z).re := by
    intro z hz
    exact finiteCoordinateHermitianForm_positive _ (e z)
      (fun he ↦ hz (e.injective (he.trans e.map_zero.symm)))
  have hκ := (referenceProductPointHom_properties n m).1
  have hκsmooth := (referenceProductPointHom_properties n m).2
  have hρ : IsSmoothLocallyFinite (I := J₀) (ρ «μ» x) :=
    isSmoothLocallyFinite_of_coordinates J₀ κ hκsmooth (S «μ» x).coaction
  have hspan : (N).parabolicData.parabolic.toSubmodule ⊔
      (P).pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change (N).parabolicData.parabolic.toSubmodule ⊔ (P).inclusion.range.toSubmodule = ⊤
    exact (congrArg (fun Q : LieSubalgebra ℂ g ↦
      (N).parabolicData.parabolic.toSubmodule ⊔ Q.toSubmodule = ⊤)
        (P).range_eq_fixed).mpr
          (quaternionicNormalizedParabolic_compact_sum («s» := s) m)
  have hsep : ∀ v, (∀ k : K₀, ev «μ» x (ρ «μ» x k v) = 0) → v = 0 :=
    (N).parameterEvaluation_separating_compact_translates
      (P).preservesBracket (Z «μ») hspan κ hκ (χ «μ» x)
  letI : (Measure.haar : Measure K₀).IsMulRightInvariant := isMulRightInvariant_haar_of_compact
  refine (exists_compactEvaluationHaarForm (I := J₀) (ρ «μ» x) hρ
    (ev «μ» x) hsep Measure.haar b hb hp).elim fun B hB ↦ ?_
  exact ⟨b, B, hb, hp, hB.2.1, hB.2.2.1, hB.2.2.2, hB.1⟩

/-- The actual affine family and its constructed positive compact reference
form have a symmetric moving direction on the original real Lie algebra.
All compact identifications, infinitesimal actions, evaluation identities
and reference forms are constructed from the original datum. -/
theorem quaternionicResidualOrdinaryStandard_exists_symmetricCompactFamily
    («μ» : Weight s) (F : QuaternionicDeformationParameters s m «μ») :
    ∃ E : ∀ v : ℝ, (S «μ» (F.exponentsAt 0)).V ≃ₗ[ℂ] (S «μ» (F.exponentsAt v)).V,
      (∀ v, (E v).toLinearMap.rTensor A ∘ₗ (S «μ» (F.exponentsAt 0)).coact =
        (S «μ» (F.exponentsAt v)).coact ∘ₗ (E v).toLinearMap) ∧
      (∀ v u, ev «μ» (F.exponentsAt v) (E v u) = ev «μ» (F.exponentsAt 0) u) ∧
      ∃ π : ℝ → g →ₗ⁅ℂ⁆ Module.End ℂ (S «μ» (F.exponentsAt 0)).V,
        (∀ v X u, E v (π v X u) = (S «μ» (F.exponentsAt v)).action X (E v u)) ∧
        (∀ v X u, π v X u = π 0 X u + (v : ℂ) • (π 1 X u - π 0 X u)) ∧
        (∀ v (k : K₀) X u, ρ «μ» (F.exponentsAt 0) k (π v X u) =
          π v (atPoint (κ k).ofConv (P).pairCoordinates.adjoint X)
            (ρ «μ» (F.exponentsAt 0) k u)) ∧
        ∃ B : (S «μ» (F.exponentsAt 0)).V →ₗ⋆[ℂ] (S «μ» (F.exponentsAt 0)).V →ₗ[ℂ] ℂ,
          B.IsSymm ∧ (∀ u ≠ 0, 0 < (B u u).re) ∧
          (∀ k : K₀, ∀ u w,
            B (ρ «μ» (F.exponentsAt 0) k u) (ρ «μ» (F.exponentsAt 0) k w) = B u w) ∧
          (∀ (Y : g₀) u w,
            B (π 1 ((1 : ℂ) ⊗ₜ[ℝ] Y) u - π 0 ((1 : ℂ) ⊗ₜ[ℝ] Y) u) w =
              B u (π 1 ((1 : ℂ) ⊗ₜ[ℝ] Y) w - π 0 ((1 : ℂ) ⊗ₜ[ℝ] Y) w)) ∧
          ∀ v X u, ev «μ» (F.exponentsAt 0) (π v X u - π 0 X u) =
            ((v : ℂ) * quaternionicMovingBlockTrace m F.moving X) • ev «μ» (F.exponentsAt 0) u := by
  refine F.exists_normalizedStandardAffineCompactFamily.elim fun E hTransport ↦ ?_
  refine hTransport.2.2.elim fun π hAction ↦ ?_
  have hE := hTransport.1
  have hπ := hAction.1
  have hEval := hAction.2.2
  refine (quaternionicResidualOrdinaryStandard_exists_compactReference
    n m «μ» (F.exponentsAt 0)).elim fun b hb ↦ ?_
  refine hb.elim fun B hForm ↦ ?_
  have hB := hForm.2.2.2.2.2
  have hnatural (v : ℝ) (k : K₀) (u : (S «μ» (F.exponentsAt 0)).V) :
      ρ «μ» (F.exponentsAt v) k (E v u) = E v (ρ «μ» (F.exponentsAt 0) k u) :=
    atPoint_natural (κ k).ofConv (c := (S «μ» (F.exponentsAt 0)).coaction)
      (d := (S «μ» (F.exponentsAt v)).coaction) (E v).toLinearMap (hE v) u
  have hcov (v : ℝ) (k : K₀) (X : g) (u : (S «μ» (F.exponentsAt 0)).V) :
      ρ «μ» (F.exponentsAt 0) k (π v X u) =
        π v (atPoint (κ k).ofConv (P).pairCoordinates.adjoint X)
          (ρ «μ» (F.exponentsAt 0) k u) := by
    apply (E v).injective
    calc
      E v (ρ «μ» (F.exponentsAt 0) k (π v X u)) =
          ρ «μ» (F.exponentsAt v) k (E v (π v X u)) := (hnatural v k _).symm
      _ = ρ «μ» (F.exponentsAt v) k ((S «μ» (F.exponentsAt v)).action X (E v u)) :=
        congrArg (ρ «μ» (F.exponentsAt v) k) (hπ v X u)
      _ = (S «μ» (F.exponentsAt v)).action
          (atPoint (κ k).ofConv (P).pairCoordinates.adjoint X)
          (ρ «μ» (F.exponentsAt v) k (E v u)) :=
        (S «μ» (F.exponentsAt v)).atPoint_action (κ k).ofConv X (E v u)
      _ = E v (π v (atPoint (κ k).ofConv (P).pairCoordinates.adjoint X)
          (ρ «μ» (F.exponentsAt 0) k u)) := by
        exact (congrArg (fun z : (S «μ» (F.exponentsAt v)).V ↦
          (S «μ» (F.exponentsAt v)).action
            (atPoint (κ k).ofConv (P).pairCoordinates.adjoint X) z)
              (hnatural v k u)).trans (hπ v _ _).symm
  have hκreal (k : K₀) : (CoordinateConjugation.complexification A₀).point (κ k) = κ k := by
    exact (quaternionicCompactPair_real_points (s + m) s).2 k
  have hreal (k : K₀) (Y : g₀) :
      star (quaternionicMovingBlockTrace m F.moving
        (atPoint (κ k).ofConv (P).pairCoordinates.adjoint ((1 : ℂ) ⊗ₜ[ℝ] Y))) =
      quaternionicMovingBlockTrace m F.moving
        (atPoint (κ k).ofConv (P).pairCoordinates.adjoint ((1 : ℂ) ⊗ₜ[ℝ] Y)) := by
    have hc := quaternionicCompactOriginalAdjoint_conjugation (s + m) s (κ k)
      ((1 : ℂ) ⊗ₜ[ℝ] Y)
    rw [hκreal] at hc
    change complexificationConjugation g₀
        (atPoint (κ k).ofConv (P).pairCoordinates.adjoint ((1 : ℂ) ⊗ₜ[ℝ] Y)) =
      atPoint (κ k).ofConv (P).pairCoordinates.adjoint
        (complexificationConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] Y)) at hc
    simp only [complexificationConjugation_tmul, map_one] at hc
    exact ((movingTrace_conjugation s m F.moving _).symm.trans
      (congrArg (quaternionicMovingBlockTrace m F.moving) hc))
  have hd (X : g) (u : (S «μ» (F.exponentsAt 0)).V) :
      ev «μ» (F.exponentsAt 0) (π 1 X u - π 0 X u) =
        quaternionicMovingBlockTrace m F.moving X • ev «μ» (F.exponentsAt 0) u := by
    simpa only [Complex.ofReal_one, one_mul] using hEval 1 X u
  have hdcov (k : K₀) (X : g) (u : (S «μ» (F.exponentsAt 0)).V) :
      ρ «μ» (F.exponentsAt 0) k (π 1 X u - π 0 X u) =
        π 1 (atPoint (κ k).ofConv (P).pairCoordinates.adjoint X)
          (ρ «μ» (F.exponentsAt 0) k u) -
        π 0 (atPoint (κ k).ofConv (P).pairCoordinates.adjoint X)
          (ρ «μ» (F.exponentsAt 0) k u) :=
    (map_sub (ρ «μ» (F.exponentsAt 0) k) (π 1 X u) (π 0 X u)).trans
      (congrArg₂ (· - ·) (hcov 1 k X u) (hcov 0 k X u))
  refine ⟨E, hE, hTransport.2.1, π, hπ, hAction.2.1, hcov, B,
    hForm.2.2.1, hForm.2.2.2.1, hForm.2.2.2.2.1, ?_, hEval⟩
  intro Y u w
  exact moving_action_symmetric_of_compactIntegral
    (ρ «μ» (F.exponentsAt 0)) (ev «μ» (F.exponentsAt 0))
    (π 1 ((1 : ℂ) ⊗ₜ[ℝ] Y) - π 0 ((1 : ℂ) ⊗ₜ[ℝ] Y))
    (fun k ↦ quaternionicMovingBlockTrace m F.moving
      (atPoint (κ k).ofConv (P).pairCoordinates.adjoint ((1 : ℂ) ⊗ₜ[ℝ] Y)))
    (fun k ↦ hreal k Y) (fun k v ↦ by
      change ev «μ» (F.exponentsAt 0)
        (ρ «μ» (F.exponentsAt 0) k
          (π 1 ((1 : ℂ) ⊗ₜ[ℝ] Y) v - π 0 ((1 : ℂ) ⊗ₜ[ℝ] Y) v)) = _
      exact (congrArg (ev «μ» (F.exponentsAt 0))
        (hdcov k ((1 : ℂ) ⊗ₜ[ℝ] Y) v)).trans (hd _ _)) Measure.haar b B hB u w

end OriginalCompactReference

end ClassicalFPP.SectionFive
