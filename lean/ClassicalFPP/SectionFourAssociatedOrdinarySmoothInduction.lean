import ClassicalFPP.SectionFourAssociatedOrdinaryFlagPlaneBlocks
import ClassicalFPP.SectionFourOrdinaryProjectiveProductCompact
import ClassicalFPP.SectionFourOrdinarySchemeNormalization
import ClassicalFPP.SectionFourPlaneProductSmoothness
import ClassicalFPP.ParabolicCompactSmoothness

/-! Normalized smooth induction on associated real parabolics, with
their common compact realization. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra Representation WithConv
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2400000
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
local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "I" => LinearLeviPlaneIndices Fib
local notation "C" => centralLinearLeviCoordinates s hs hpos mu hmu hlen hform
local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "i₀" => centralOrdinaryCompactRealInclusion hs
local notation "E" => symplecticMatrixPointEquiv ℝ ℝ n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable (J : OrdinaryInduction.SRV.InductionGeometry
    (centralOriginalCartanGeometry s hs hpos mu hmu hlen hform)
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
    (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu))
  (x : centralSplitFunctions s hs)
  (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
  (y : centralSplitFunctions s hs)
  (hxy : ∀ a b, w x.val a = w x.val b ↔ w y.val a = w y.val b)
  (F : SplitFlagSmoothScheme y.val)

local notation "P" => (F.parabolic : Grp (Over Base))
local notation "Pᵣ" => (pt ⟶ (P).X)
local notation "p₀" => F.originalParabolicRealEquiv hs
local notation "p₁" => F.originalRealParabolicInclusion hs

private local instance : Smooth (P).X.hom := F.parabolic_smooth
private local instance : IsAffine (P).X.left := by
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left
private local instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n
private local instance : Smooth (KG).X.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ (compactSymplecticCoordinateAlgebra n))))
  exact (HasRingHomProperty.Spec_iff («P» := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))
private local instance : CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
  FiniteDimensional.complete ℝ _
private local instance : ChartedSpace (Matrix (Fin 2) (Fin 2) ℝ)
    (Matrix.GeneralLinearGroup (Fin 2) ℝ) := Units.instChartedSpace

private theorem continuous_associatedFlagBlock {D : Type*} [Fintype D] [DecidableEq D]
    (a : D → Fin n ⊕ Fin n) (m : Pᵣ → Matrix.GeneralLinearGroup D ℝ)
    (hm : ∀ p, (m p).val = (F.parabolicRealEquiv p).val.val.submatrix a a) :
    Continuous m := by
  apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
  exact ((continuous_parabolicMatrix F).matrix_submatrix a a).congr (fun p ↦ (hm p).symm)

theorem centralOrdinaryAssociatedSchemePlaneBlocks_smooth (q : I) :
    ContMDiff (Chart P) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞
      (fun p : Pᵣ ↦ centralOrdinaryAssociatedFlagPlaneBlocks hs hpos mu hmu hlen hform J x hx y hxy (p₀ p) q) := by
  let b := centralOrdinaryAssociatedFlagPlaneBlocks hs hpos mu hmu hlen hform J x hx y hxy
  let m := (Pi.evalMonoidHom _ q).comp (b.comp (p₀).toMonoidHom)
  apply TauCeti.Lie.contMDiff_of_continuous_monoidHom m
  apply continuous_associatedFlagBlock hs y F (fun i ↦ Sum.inl ((C).planeIndex q i).val)
  intro p
  change (centralOrdinaryAssociatedFlagPlaneBlocks hs hpos mu hmu hlen hform J x hx y hxy (p₀ p) q).val = _
  rw [centralOrdinaryAssociatedFlagPlaneBlocks_matrix, F.originalParabolicRealEquiv_mixedMatrix]

variable (S : Finset (centralOrdinaryLineIndices (n := n) s))

private theorem centralOrdinaryAssociatedSchemeLineSigns_smooth :
    ContMDiff (Chart P) 𝓘(ℝ, ℂ) ∞
      (fun p : Pᵣ ↦ (centralOrdinaryAssociatedFlagLineSigns hs hpos mu hmu hlen hform J x hx y hxy S (p₀ p) : ℂ)) := by
  let b := centralOrdinaryAssociatedFlagFiberBlock hs hpos mu hmu hlen hform J x hx y hxy
  let χ := (centralOrdinaryAssociatedFlagLineSigns hs hpos mu hmu hlen hform J x hx y hxy S).comp (p₀).toMonoidHom
  have hχ : Continuous χ := by
    change Continuous (fun p : Pᵣ ↦ (∏ q ∈ S, MatrixNormalization.detSignCharacter.comp (b q.val)) (p₀ p))
    simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
    apply continuous_finsetProd
    intro q _
    apply MatrixNormalization.detSignCharacter_continuous.comp
    apply continuous_associatedFlagBlock hs y F (fun i : Fib q.val ↦ Sum.inl i.val)
    intro p
    change (centralOrdinaryAssociatedFlagFiberBlock hs hpos mu hmu hlen hform J x hx y hxy q.val (p₀ p)).val = _
    rw [centralOrdinaryAssociatedFlagFiberBlock_matrix, F.originalParabolicRealEquiv_mixedMatrix]
  exact Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom χ hχ)

/-- Normalized induction on an associated real flag uses the original
plane and line coefficient and the continuous parameter on its Levi. -/
def centralOrdinaryAssociatedSchemeProjectiveAction (ν : Module.Dual ℂ (G).splitSpace) :
    Representation ℂ Pᵣ (planeProductFunctions I) :=
  scalarCharacterTwist (centralOrdinarySchemeNormalizedCharacter hs hpos mu hmu hlen hform y F ν)
    ((centralOrdinaryAssociatedFlagProjectiveAction hs hpos mu hmu hlen hform J x hx y hxy S).comp
      (p₀).toMonoidHom)

private theorem centralOrdinaryAssociatedSchemeProjectiveAction_orbit_smooth
    (ν : Module.Dual ℂ (G).splitSpace) (v : planeProductFunctions I) (hv : v ∈ planeProductModeSpan) :
    ContMDiff (Chart P) 𝓘(ℝ, planeProductFunctions I) ∞
      (fun p : Pᵣ ↦ centralOrdinaryAssociatedSchemeProjectiveAction hs hpos mu hmu hlen hform
        J x hx y hxy F S ν p v) := by
  have hν := centralOrdinarySchemeNormalizedCharacter_smooth hs hpos mu hmu hlen hform y F ν
  have hS := centralOrdinaryAssociatedSchemeLineSigns_smooth hs hpos mu hmu hlen hform J x hx y hxy F S
  have hp := contMDiff_planeProduct_orbit_of_mem_span (IP := Chart P)
    (fun p : Pᵣ ↦ centralOrdinaryAssociatedFlagPlaneBlocks hs hpos mu hmu hlen hform J x hx y hxy (p₀ p))
    (centralOrdinaryAssociatedSchemePlaneBlocks_smooth hs hpos mu hmu hlen hform J x hx y hxy F) v hv
  let : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, planeProductFunctions I) ∞ ℂ (planeProductFunctions I) :=
    ⟨by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contDiff_smul.contMDiff⟩
  exact hν.smul (hS.smul hp)

open private coindRealModule coindRealScalarTower from ClassicalFPP.ParabolicCompactSmoothness
attribute [local instance 2000] coindRealModule coindRealScalarTower

set_option synthInstance.maxHeartbeats 120000 in
/-- Restriction gives the same compact realization for every associated
flag and continuous parameter, with literal evaluation on the real
maximal compact group. -/
theorem centralOrdinaryAssociatedSchemeProjectiveAction_compactEquiv
    (ν : Module.Dual ℂ (G).splitSpace) :
    let σ := centralOrdinaryAssociatedSchemeProjectiveAction hs hpos mu hmu hlen hform J x hx y hxy F S ν
    let ρ := centralOrdinaryProjectiveCompactAction hs hpos mu hmu hlen hform S
    let W := smoothCompactFiniteSections (IG := Chart SpG) p₁ k₀ σ
    let U := smoothLocallyFinitePart (Chart KG) (coind i₀ ρ)
    ∃ e : Representation.Equiv W.toRepresentation U.toRepresentation,
      ∀ (f : W.toSubmodule) (u : pt ⟶ (KG).X),
        ((e f).val : coindV i₀ ρ).val u = (f.val : coindV p₁ σ).val (k₀ u) := by
  intro σ ρ W U
  obtain ⟨j₀, hcomm, hC⟩ :=
    F.exists_associatedOrdinaryCompactIntersection hs hpos mu hmu hlen hform J x hx y hxy
  have hρ : σ.comp j₀ = ρ := by
    apply MonoidHom.ext
    intro z
    let p := p₀ (j₀ z)
    have hm : (E) (k₀ (i₀ z)) = p.val :=
      (congrArg (E) (hcomm z)).symm.trans (F.originalRealParabolicInclusion_matrix hs (j₀ z))
    have horth : p.val.val.transpose * p.val.val = 1 := by
      rw [← hm]
      exact originalSymplecticCompactInclusion_orthogonal n (i₀ z)
    let k : symplecticOrthogonalSubgroup (Fin n) :=
      ⟨p.val, (Matrix.mem_orthogonalGroup_iff' _ _).mpr horth⟩
    let g : centralRealSplitFlagParabolic hs x.val :=
      ⟨p.val, (centralRealSplitFlagParabolic_compact_iff_of_same_signed_eigenspaces
        hs x.val y.val hxy k).mpr p.property⟩
    have hmatrix : g.val.val = centralOriginalOrdinaryCompactPointMatrix s hs ℝ z.ofConv := by
      change p.val.val = _
      rw [← hm, centralOrdinaryCompactRealInclusion_matrix hs]
    have hν := centralOrdinarySchemeNormalizedCharacter_eq_one_at_compact hs hpos mu hmu hlen hform
      y F ν (j₀ z) (i₀ z) (hcomm z)
    change (centralOrdinarySchemeNormalizedCharacter hs hpos mu hmu hlen hform y F ν (j₀ z) : ℂ) •
      centralOrdinaryAssociatedFlagProjectiveAction hs hpos mu hmu hlen hform J x hx y hxy S p = ρ z
    rw [hν, Units.val_one, one_smul,
      centralOrdinaryAssociatedFlagProjectiveAction_eq hs hpos mu hmu hlen hform J x hx y hxy S p g rfl]
    exact centralOrdinaryFlagProjectiveAction_compact hs hpos mu hmu hlen hform S J x hx g z hmatrix
  have hσ (v : planeProductFunctions I) (hv : v ∈ kFiniteVectors (σ.comp j₀)) :
      ContMDiff (Chart P) 𝓘(ℝ, planeProductFunctions I) ∞ (fun p ↦ σ p v) := by
    rw [hρ] at hv
    have hfin := (centralOrdinaryProjectiveCompactFinite hs hpos mu hmu hlen hform S v).mp hv
    rw [planeProductCompactFinite_eq_span] at hfin
    exact centralOrdinaryAssociatedSchemeProjectiveAction_orbit_smooth hs hpos mu hmu hlen hform
      J x hx y hxy F S ν v hfin
  have hk : ContMDiff (Chart KG) (Chart SpG) ∞ k₀ :=
    realGroupHom_smooth (originalSymplecticCompactInclusion n)
  have restrict (τ : Representation ℂ (WithConv (O₀ →ₐ[ℝ] ℝ)) (planeProductFunctions I))
      (ht : σ.comp j₀ = τ) :
      let V := smoothLocallyFinitePart (Chart KG) (coind i₀ τ)
      ∃ e : Representation.Equiv W.toRepresentation V.toRepresentation,
        ∀ (f : W.toSubmodule) (u : pt ⟶ (KG).X),
          ((e f).val : coindV i₀ τ).val u = (f.val : coindV p₁ σ).val (k₀ u) := by
    subst τ
    exact exists_smoothCompactFinite_restriction_of_finite_inducing
      (IK := Chart KG) p₁ k₀ j₀ i₀ hcomm σ hC hk hσ (F.originalRealParabolicCompact_localFactorization hs)
  exact restrict ρ hρ

end ClassicalFPP.SectionFour
