import ClassicalFPP.SectionFourPlaneProductStringLie
import ClassicalFPP.SectionFourOrdinaryFlagPlaneBlocks
import ClassicalFPP.SectionFourOrdinarySchemeNormalization
import ClassicalFPP.SectionFourPlaneProductSmoothness

/-! Smoothness of the prescribed plane and line action of the actual
ordinary parabolic. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter LieAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator PiTensorProduct TensorProduct Topology
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open OrdinaryInduction RealPlane

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "F" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "I" => LinearLeviPlaneIndices F
local notation "c₀" => centralRealCartanChange s hs

variable (J : OrdinaryInduction.SRV.InductionGeometry
    (centralOriginalCartanGeometry s hs hpos mu hmu hlen hform)
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
    (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (P₀ : SplitFlagSmoothScheme x.val)

local notation "P" => (P₀.parabolic : Grp (Over Base))
local notation "Pᵣ" => (pt ⟶ (P).X)
local notation "p₀" => P₀.originalParabolicRealEquiv hs

private local instance : Smooth (P).X.hom := P₀.parabolic_smooth
private local instance : IsAffine (P).X.left := by
  let : IsClosedImmersion P₀.parabolic.arrow.hom.hom.left := P₀.parabolic_closed
  exact isAffine_of_isAffineHom P₀.parabolic.arrow.hom.hom.left

private theorem continuous_ordinaryFlagFiberBlock (q : Fin (n - s)) :
    Continuous (fun p : Pᵣ ↦ centralOrdinaryFlagFiberBlock hs hpos mu hmu hlen hform J x hx q (p₀ p)) := by
  apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
  refine ((continuous_parabolicMatrix P₀).matrix_submatrix
    (fun i : F q ↦ Sum.inl i.val) (fun i : F q ↦ Sum.inl i.val)).congr (fun p ↦ ?_)
  change _ = (centralOrdinaryFlagFiberBlock hs hpos mu hmu hlen hform J x hx q (p₀ p)).val
  rw [centralOrdinaryFlagFiberBlock_matrix, SplitFlagSmoothScheme.originalParabolicRealEquiv_mixedMatrix]

private local instance : CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
  FiniteDimensional.complete ℝ _
private local instance : ChartedSpace (Matrix (Fin 2) (Fin 2) ℝ)
    (Matrix.GeneralLinearGroup (Fin 2) ℝ) := Units.instChartedSpace

/-- The actual flag quotient maps on the inducing planes are smooth. -/
theorem centralOrdinarySchemePlaneBlocks_smooth (q : I) :
    ContMDiff (Chart P) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞
      (fun p : Pᵣ ↦ centralOrdinaryFlagPlaneBlocks hs hpos mu hmu hlen hform J x hx (p₀ p) q) := by
  let plane := centralOrdinaryFlagPlaneBlocks hs hpos mu hmu hlen hform J x hx
  let m := (Pi.evalMonoidHom _ q).comp (plane.comp (p₀).toMonoidHom)
  apply TauCeti.Lie.contMDiff_of_continuous_monoidHom m
  apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
  let C := centralLinearLeviCoordinates s hs hpos mu hmu hlen hform
  refine ((continuous_parabolicMatrix P₀).matrix_submatrix
    (fun i ↦ Sum.inl (C.planeIndex q i).val) (fun i ↦ Sum.inl (C.planeIndex q i).val)).congr (fun p ↦ ?_)
  change _ = (plane (p₀ p) q).val
  rw [centralOrdinaryFlagPlaneBlocks_matrix, SplitFlagSmoothScheme.originalParabolicRealEquiv_mixedMatrix]

/-- Along a parabolic exponential the derivative of a plane quotient
matrix is the corresponding block of the defining parabolic tangent. -/
theorem centralOrdinarySchemePlaneBlock_exp_hasDerivAt
    (q : I) (X : P₀.RealParabolicLie) :
    let C := centralLinearLeviCoordinates s hs hpos mu hmu hlen hform
    let e : Fin 2 → Fin n ⊕ Fin n := fun i ↦ Sum.inl (C.planeIndex q i).val
    HasDerivAt (fun t : ℝ ↦
      (centralOrdinaryFlagPlaneBlocks hs hpos mu hmu hlen hform J x hx
        (p₀ (P₀.parabolicRealExp (t • X))) q).val)
      ((P₀.parabolicRealLieEquiv X).val.val.submatrix e e) 0 := by
  intro C e
  let M := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  let V : M := (P₀.parabolicRealLieEquiv X).val.val
  let r : M →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun A ↦ A.submatrix e e
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • V)) V 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const V (0 : ℝ)
  have hb := r.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  apply hb.congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro t
  rw [centralOrdinaryFlagPlaneBlocks_matrix hs hpos mu hmu hlen hform J x hx q,
    SplitFlagSmoothScheme.originalParabolicRealEquiv_mixedMatrix, P₀.parabolicRealExp_matrix, map_smul]
  rfl

/-- The complexified derivative of each plane quotient gives precisely
the traceless plane component of the ordinary Levi projection. -/
theorem centralOrdinarySchemePlaneBlock_ordinaryProjection
    (q : I) (X : P₀.RealParabolicLie) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J x hx P₀ X
    let Z : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    let C := centralLinearLeviCoordinates s hs hpos mu hmu hlen hform
    let i : Fin 2 → Fin n ⊕ Fin n := fun a ↦ Sum.inl (C.planeIndex q a).val
    RealPlane.planeTracelessProjection
        (((P₀.parabolicRealLieEquiv X).val.val.submatrix i i).map Complex.ofRealHom) =
      LinearLeviCoordinates.plane F _ C q (J.data.outer.parabolicData.projection Z) := by
  intro Y Z C i
  let A := centralOrdinaryRealParabolicMixedLieEquiv hs hpos mu hmu hlen hform J x hx
  have hY : (P₀.parabolicRealLieEquiv X).val.val = ((c₀)⁻¹).val * Y.val.val * (c₀).val := by
    have h : A Y = P₀.parabolicRealLieEquiv X := A.apply_symm_apply (P₀.parabolicRealLieEquiv X)
    rw [← h, centralOrdinaryRealParabolicMixedLieEquiv_apply, centralRealSplitFrameLieEquiv_matrix]
  have hZ : (centralRealSplitCoordinates s hs Z.val).val =
      (P₀.parabolicRealLieEquiv X).val.val.map Complex.ofRealHom := by
    change (centralRealSplitCoordinates s hs ((1 : ℂ) ⊗ₜ[ℝ] Y.val)).val = _
    rw [centralRealSplitCoordinates_matrix, symplecticComplexification_tmul, one_smul, hY,
      Matrix.map_mul, Matrix.map_mul]
    rfl
  rw [centralLinearLevi_plane_matrix]
  apply congrArg RealPlane.planeTracelessProjection
  ext a b
  change ((P₀.parabolicRealLieEquiv X).val.val (i a) (i b) : ℂ) =
    (centralRealSplitCoordinates s hs (J.data.outer.parabolicData.projection Z).val).val (i a) (i b)
  have he := centralOrdinaryGrading_signed_eq_iff hs hpos mu hmu hlen hform J x hx (i a) (i b)
  have hg := he.mpr ((C.planeIndex q a).property.trans (C.planeIndex q b).property.symm)
  rw [centralOrdinaryLeviProjection_matrix hs hpos mu hmu hlen hform J x hx Z, if_pos hg, hZ]
  rfl

/-- The derivative of the actual plane orbit along a parabolic
exponential is the prescribed degree-two action of the ordinary Levi projection. -/
theorem centralOrdinarySchemePlaneBlock_exp_discreteAction
    (q : I) (X : P₀.RealParabolicLie) (v : planeDiscreteCarrier) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J x hx P₀ X
    let Z : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    let C := centralLinearLeviCoordinates s hs hpos mu hmu hlen hform
    let curve (t : ℝ) := centralOrdinaryFlagPlaneBlocks hs hpos mu hmu hlen hform J x hx
      (p₀ (P₀.parabolicRealExp (t • X))) q
    realLieAction (planeDiscreteActualLieAction 2)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) curve 0 1) v =
      planeDiscreteLieAction 2 (LinearLeviCoordinates.plane F _ C q
        (J.data.outer.parabolicData.projection Z)) v := by
  intro Y Z C curve
  let M := Matrix (Fin 2) (Fin 2) ℝ
  let G₂ := Matrix.GeneralLinearGroup (Fin 2) ℝ
  let u := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, M) curve 0 1
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, M) ∞ curve := by
    apply (centralOrdinarySchemePlaneBlocks_smooth hs hpos mu hmu hlen hform J x hx P₀ q).comp
    exact contMDiff_lieGroupExp.comp (contDiff_id.smul contDiff_const).contMDiff
  have h₀ : curve 0 = 1 := by
    simp [curve, P₀.parabolicRealExp_zero]
  have hv : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (Units.val : G₂ → M) := Units.contMDiff_val
  have hc := mfderiv_comp_apply_of_eq («I» := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, M)) (I'' := 𝓘(ℝ, M))
    (f := curve) (g := Units.val) 0 (hv.mdifferentiableAt (by simp)) (hcurve.mdifferentiableAt (by simp))
    h₀ (1 : ℝ)
  rw [mfderiv_eq_fderiv] at hc
  change deriv (fun t ↦ (curve t).val) 0 = mfderiv 𝓘(ℝ, M) 𝓘(ℝ, M) (Units.val : G₂ → M) 1 u at hc
  have hu : mfderiv 𝓘(ℝ, M) 𝓘(ℝ, M) (Units.val : G₂ → M) 1 u =
      LieGroups.unitsLieAlgebraEquiv u := by
    rw [LieGroups.unitsLieAlgebraEquiv_apply]
    exact (DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := M)) u).symm
  have hd := (((hv.comp hcurve).mdifferentiableAt (by simp)).differentiableAt.hasDerivAt).congr_deriv (hc.trans hu)
  have hmat := hd.unique (centralOrdinarySchemePlaneBlock_exp_hasDerivAt
    hs hpos mu hmu hlen hform J x hx P₀ q X)
  change planeDiscreteLieAction 2 (planeTracelessProjection
    (MatrixNormalization.generalLinearMatrixLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] u))) v = _
  rw [MatrixNormalization.generalLinearMatrixLieEquiv_tmul, one_smul]
  change planeDiscreteLieAction 2 (planeTracelessProjection
    ((LieGroups.unitsLieAlgebraEquiv u).map Complex.ofRealHom)) v = _
  rw [hmat, centralOrdinarySchemePlaneBlock_ordinaryProjection hs hpos mu hmu hlen hform J x hx P₀ q X]

variable (S : Finset (centralOrdinaryLineIndices (n := n) s))

/-- The sign of the determinant on each chosen real line is a smooth
character of the actual parabolic, and so is their product. -/
theorem centralOrdinarySchemeLineSigns_smooth :
    ContMDiff (Chart P) 𝓘(ℝ, ℂ) ∞
      (fun p : Pᵣ ↦ (centralOrdinaryFlagLineSigns hs hpos mu hmu hlen hform J x hx S (p₀ p) : ℂ)) := by
  let χ := (centralOrdinaryFlagLineSigns hs hpos mu hmu hlen hform J x hx S).comp (p₀).toMonoidHom
  have hχ : Continuous χ := by
    change Continuous (fun p : Pᵣ ↦ (∏ q ∈ S, MatrixNormalization.detSignCharacter.comp
      (centralOrdinaryFlagFiberBlock hs hpos mu hmu hlen hform J x hx q.val)) (p₀ p))
    simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
    exact continuous_finsetProd _ (fun q _ ↦ MatrixNormalization.detSignCharacter_continuous.comp
      (continuous_ordinaryFlagFiberBlock hs hpos mu hmu hlen hform J x hx P₀ q.val))
  exact Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom χ hχ)

/-- The sign of every prescribed real line is constant on a continuous
germ through the identity. In particular, these signs contribute no
term to the infinitesimal inducing action. -/
theorem centralOrdinarySchemeLineSigns_eventually_eq_one
    {X : Type*} [TopologicalSpace X] {x₀ : X} (curve : X → Pᵣ)
    (hcurve : ContinuousAt curve x₀) (h₀ : curve x₀ = 1) :
    ∀ᶠ t in 𝓝 x₀, centralOrdinaryFlagLineSigns hs hpos mu hmu hlen hform J x hx S (p₀ (curve t)) = 1 := by
  let g (q : centralOrdinaryLineIndices (n := n) s) (t : X) :=
    centralOrdinaryFlagFiberBlock hs hpos mu hmu hlen hform J x hx q.val (p₀ (curve t))
  have h (q : centralOrdinaryLineIndices (n := n) s) :
      ∀ᶠ t in 𝓝 x₀, MatrixNormalization.detSignCharacter (g q t) = 1 :=
    MatrixNormalization.detSignCharacter_eventually_eq_one _ ((continuous_ordinaryFlagFiberBlock
      hs hpos mu hmu hlen hform J x hx P₀ q.val).continuousAt.comp hcurve)
      (by simp [g, h₀])
  filter_upwards [S.eventually_all.mpr (fun q _ ↦ h q)] with t ht
  simp only [centralOrdinaryFlagLineSigns, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
  exact Finset.prod_eq_one ht

/-- The normalized inducing representation of the chosen real
parabolic on the uniform-norm product coefficient. -/
def centralOrdinarySchemeProjectiveAction (ν : Module.Dual ℂ (G).splitSpace) :
    Representation ℂ Pᵣ (planeProductFunctions I) :=
  scalarCharacterTwist (centralOrdinarySchemeNormalizedCharacter hs hpos mu hmu hlen hform x P₀ ν)
    ((centralOrdinaryFlagProjectiveAction hs hpos mu hmu hlen hform J x hx S).comp (p₀).toMonoidHom)

/-- The normalized inducing operators act continuously on the product
coefficient in the uniform norm. -/
theorem centralOrdinarySchemeProjectiveAction_continuous
    (ν : Module.Dual ℂ (G).splitSpace) (p : Pᵣ) :
    Continuous (centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J x hx P₀ S ν p :
      planeProductFunctions I → planeProductFunctions I) := by
  exact continuous_const.smul (continuous_const.smul (continuous_planeProductAction _))

/-- Every vector in the joint Laurent span has a smooth orbit under the
normalized inducing representation. -/
theorem centralOrdinarySchemeProjectiveAction_orbit_smooth
    (ν : Module.Dual ℂ (G).splitSpace) (v : planeProductFunctions I) (hv : v ∈ planeProductModeSpan) :
    ContMDiff (Chart P) 𝓘(ℝ, planeProductFunctions I) ∞
      (fun p : Pᵣ ↦ centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J x hx P₀ S ν p v) := by
  have hν := centralOrdinarySchemeNormalizedCharacter_smooth hs hpos mu hmu hlen hform x P₀ ν
  have hS := centralOrdinarySchemeLineSigns_smooth hs hpos mu hmu hlen hform J x hx P₀ S
  have hp := contMDiff_planeProduct_orbit_of_mem_span (IP := Chart P)
    (fun p : Pᵣ ↦ centralOrdinaryFlagPlaneBlocks hs hpos mu hmu hlen hform J x hx (p₀ p))
    (centralOrdinarySchemePlaneBlocks_smooth hs hpos mu hmu hlen hform J x hx P₀) v hv
  letI : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, planeProductFunctions I) ∞ ℂ (planeProductFunctions I) :=
    ⟨by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contDiff_smul.contMDiff⟩
  exact hν.smul (hS.smul hp)

private theorem hasDerivAt_congrNearZero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : ℝ → V) (v : V) (h : HasDerivAt f v 0)
    (hg : g =ᶠ[𝓝 (0 : ℝ)] f) : HasDerivAt g v 0 :=
  h.congr_of_eventuallyEq hg

/-- The normalized inducing action on an elementary tensor differentiates
to the sum of the ordinary plane actions, the algebraic half-density,
and the split parameter. -/
theorem centralOrdinarySchemeProjectiveAction_exp_hasDerivAt
    (ν : Module.Dual ℂ (G).splitSpace) (X : P₀.RealParabolicLie) (v : I → planeDiscreteCarrier) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J x hx P₀ X
    let Z : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    let C := centralLinearLeviCoordinates s hs hpos mu hmu hlen hform
    let w := (planeProductStringEquiv (PiTensorProduct.tprod ℂ v)).val
    let p (t : ℝ) := P₀.parabolicRealExp (t • X)
    HasDerivAt (fun t ↦ centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J x hx P₀ S ν (p t) w)
      ((J.data.outer.halfDensity.differential Z + (J.data.outerSplit.character ν).differential Z) • w +
        ∑ q : I, (planeProductStringEquiv (PiTensorProduct.tprod ℂ (Function.update v q
          (planeDiscreteLieAction 2 (LinearLeviCoordinates.plane F _ C q
            (J.data.outer.parabolicData.projection Z)) (v q))))).val) 0 := by
  intro Y Z C w p
  let curve (t : ℝ) := centralOrdinaryFlagPlaneBlocks hs hpos mu hmu hlen hform J x hx (p₀ (p t))
  let N := centralOrdinarySchemeNormalizedCharacter hs hpos mu hmu hlen hform x P₀ ν
  have hp : ContMDiff 𝓘(ℝ, ℝ) (Chart P) ∞ p :=
    contMDiff_lieGroupExp.comp (contDiff_id.smul contDiff_const).contMDiff
  have hp₀ : p 0 = 1 := by simp [p, P₀.parabolicRealExp_zero]
  have hcurve₀ : curve 0 = 1 := by simp [curve, hp₀]
  have hcurve (q : I) := (centralOrdinarySchemePlaneBlocks_smooth hs hpos mu hmu hlen hform J x hx P₀ q).comp hp
  have h := hasDerivAt_planeProductString_tprod curve hcurve hcurve₀ v
  simp only [centralOrdinarySchemePlaneBlock_exp_discreteAction hs hpos mu hmu hlen hform J x hx P₀,
    curve, p] at h
  have hN := centralOrdinarySchemeNormalizedCharacter_hasDerivAt hs hpos mu hmu hlen hform J x hx P₀ ν X
  have hprod := hN.smul h
  change HasDerivAt (fun t ↦ (N (p t) : ℂ) • planeProductAction (curve t) w) _ 0 at hprod
  simp only [zero_smul, P₀.parabolicRealExp_zero, map_one, Units.val_one, one_smul,
    Module.End.one_apply] at hprod
  rw [add_comm] at hprod
  refine hasDerivAt_congrNearZero (V := planeProductFunctions I)
    (fun t ↦ (N (p t) : ℂ) • planeProductAction (curve t) w)
    (fun t ↦ centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J x hx P₀ S ν (p t) w)
    _ hprod ?_
  filter_upwards [centralOrdinarySchemeLineSigns_eventually_eq_one hs hpos mu hmu hlen hform J x hx P₀ S p
    hp.continuous.continuousAt hp₀] with t ht
  change (N (p t) : ℂ) •
      ((centralOrdinaryFlagLineSigns hs hpos mu hmu hlen hform J x hx S (p₀ (p t)) : ℂ) •
        planeProductAction (curve t) w) = (N (p t) : ℂ) • planeProductAction (curve t) w
  rw [ht, Units.val_one, one_smul]

end ClassicalFPP.SectionFour
