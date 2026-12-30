import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberFrobeniusLines
import AlgebraicFPP.Symplectic.ChamberFrobeniusRestriction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryHomMultiplicity
import ClassicalFPP.SectionFiveExchangeOriginalCompact

/-! Nonvanishing of the reordered Frobenius map on the extremal line. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ}
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Ray" => Set.Ici (0 : ℝ)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {lam : Weight s}

private local instance chamberLocalTensorGroup (degrees : Weight s) :
    AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "regPrm" => quaternionicResidualRegularParameters s
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates s m regPrm
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m regPrm).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m regPrm


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

variable (F : QuaternionicDeformationParameters s m lam) (t : Set.Ici (0 : ℝ))
local notation "chamberFamily" => quaternionicChamberStandardFamily s m lam F.exponentsAt

variable {δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)}
    {lowestNegativeType : CompactType (quaternionicCompactCoordinateAlgebra s)}
    {lowestNegativeCoordinates : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin lowestNegativeType.dim → ℂ)}
    (hLowestNegativeCoordinates : ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) →ₐ[ℂ] ℂ)
      (u : Fin δ.dim → ℂ), lowestNegativeCoordinates (atPoint k δ.action u) =
        atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
          (quaternionicCompactCoordinateAlgebra s)).toAlgHom) lowestNegativeType.action
            (lowestNegativeCoordinates u))

local notation "lowestNegativeSymplectic" =>
  (quaternionicCompactSymplecticRepresentation s lowestNegativeType.action)
local notation "lowestNegativeQuarterTurn" => (symplecticSignConjugatingElement (Fin s))
variable
    (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Set.Ici (0 : ℝ)) (a : QuaternionicOrdinaryChamber s) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V),
        letI := c
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).coaction
        ∀ (f g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).V),
          (∀ z, quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (f z) =
            quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (g z)) → f = g)

include hLowestNegativeCoordinates hChamberEvaluationInjective

theorem hLowestUntwistedFrobeniusHighest
    (hδ : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam)) (a : QuaternionicOrdinaryChamber s) :
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
      (v : Fin lowestNegativeType.dim → ℂ), f ≠ 0 → v ≠ 0 →
      (∀ j : Fin s, quaternionicCompactMatrixAction s lowestNegativeType.action
        (minusculeDiagonal (Pi.single j (1 : ℂ))).val v = (lam j : ℂ) • v) →
      ∃ c : ℂ, c ≠ 0 ∧
        lowestUntwistedFrobenius F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) a f v = c • quaternionicResidualCoefficientHighest lam := by
  letI := δ.action
  letI := (chamberFamily t.val a).coaction
  intro f v hf hv hvWeight
  let B := quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
  letI : CommRing B := inferInstance
  letI : Algebra ℂ B := inferInstance
  letI : Module ℂ B := Algebra.toModule
  letI : HopfAlgebra ℂ B := inferInstance
  let r := (quaternionicLieCentralizerRestriction (s + m) s
    ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
      (quaternionicResidualRegularParameters s))).hom
  let d := corestrictRationalComodule (C := globalCoordinates) (D := B) r.toCoalgHom δ.action
  let Z := quaternionicResidualOrdinarySymmetricCoefficient s m lam
  let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
  let Q := lowestNegativeSymplectic lowestNegativeQuarterTurn
  let u := lowestNegativeCoordinates.symm (Q v)
  letI := d
  letI := Z.coaction
  let Φ := (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective δ a f).choose
  have hΦ : Φ ≠ 0 := (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective δ a f).choose_spec.2 hf
  have hQv : Q v ≠ 0 := by
    intro h
    apply hv
    have h' := congrArg (lowestNegativeSymplectic lowestNegativeQuarterTurn⁻¹) h
    change (lowestNegativeSymplectic lowestNegativeQuarterTurn⁻¹ * Q) v = _ at h'
    dsimp only [Q] at h'
    rw [← map_mul, inv_mul_cancel, map_one, map_zero] at h'
    exact h'
  have hu : u ≠ 0 := fun h ↦ hQv (lowestNegativeCoordinates.symm.injective
    (h.trans lowestNegativeCoordinates.symm.map_zero.symm))
  have hweight : u ∈ quaternionicResidualOrdinarySourceWeightSpace s m δ (fun i ↦ (lam i : ℤ)) := by
    apply (quaternionicResidualOrdinarySourceWeightSpace_mem_iff s m δ lowestNegativeType
      lowestNegativeCoordinates hLowestNegativeCoordinates _ _).mpr
    rw [show lowestNegativeCoordinates u = Q v from lowestNegativeCoordinates.apply_symm_apply _]
    apply (mem_quaternionicCompactDiagonalWeightSpace s lowestNegativeType.action _ _).mpr
    intro j
    let H := (minusculeDiagonal (Pi.single j (1 : ℂ))).val
    have hSign : exchangeSignLieEquiv (Fin s) H = H := by
      apply Subtype.ext
      rw [exchangeSignLieEquiv_val]
      let D := Matrix.diagonal (Pi.single j (1 : ℂ))
      change symplecticSignMatrix (Fin s) ℂ * Matrix.fromBlocks D 0 0 (-D.transpose) *
        symplecticSignMatrix (Fin s) ℂ = Matrix.fromBlocks D 0 0 (-D.transpose)
      simp only [symplecticSignMatrix, Matrix.fromBlocks_multiply, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero]
    have h := hQuarterTurnCompactCovariance lowestNegativeType.action H v
    rw [hSign, hvWeight, map_smul] at h
    simpa only [Int.cast_natCast] using h
  have hΦu : Φ u ≠ 0 := quaternionicResidualOrdinaryHom_detects_highest s m δ lam hδ u hweight hu Φ hΦ
  let L₀ := quaternionicResidualOrdinaryHighestSpace s m lam
  have hmem : Φ u ∈ L₀ := by
    apply (Submodule.mem_iInf _).mpr
    intro z
    apply (Submodule.mem_iInf _).mpr
    intro w
    apply Module.End.mem_eigenspace_iff.mpr
    let p := quaternionicResidualOrdinaryDiagonalPoint s m z w
    have h := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp
      ((Submodule.mem_iInf _).mp hweight z) w)
    change atPoint (p.comp r.toAlgHom) δ.action u = _ at h
    have hU : atPoint p d u = (∏ i, (z i : ℂ) ^ lam i) • u := by
      rw [SectionFour.pairCoordinate_corestrict_atPoint]
      simpa only [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_pow_eq_pow_val] using h
    exact (atPoint_natural (c := d) (d := Z.coaction) p Φ.toLinearMap Φ.map_coact u).trans
      ((congrArg Φ.toLinearMap hU).trans (map_smul _ _ _))
  let y := C.symm (quaternionicResidualCoefficientHighest lam)
  have hy : y ∈ L₀ := by
    apply (Submodule.mem_iInf _).mpr
    intro z
    apply (Submodule.mem_iInf _).mpr
    intro w
    exact Module.End.mem_eigenspace_iff.mpr (quaternionicResidualOrdinaryHighest_diagonal s m lam z w)
  have hy₀ : y ≠ 0 := fun h ↦ quaternionicResidualCoefficientHighest_ne_zero lam
    ((C.apply_symm_apply _).symm.trans ((congrArg C h).trans (map_zero C)))
  let y₀ : L₀ := ⟨y, hy⟩
  have hy₀' : y₀ ≠ 0 := fun h ↦ hy₀ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' y₀ hy₀').mp
    (quaternionicResidualOrdinaryHighestSpace_finrank s m lam) ⟨Φ u, hmem⟩
  have hc' : c • y = Φ u := congrArg Subtype.val hc
  have hc₀ : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hc'
    exact hΦu hc'.symm
  refine ⟨c, hc₀, ?_⟩
  calc
    lowestUntwistedFrobenius F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) a f v = C (Φ u) :=
      ((hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective δ a f).choose_spec.1 u).symm
    _ = C (c • y) := congrArg (fun z : Z.V ↦ C z) hc'.symm
    _ = c • C y := C.map_smul c y
    _ = c • quaternionicResidualCoefficientHighest lam :=
      congrArg (fun z ↦ c • z) (C.apply_symm_apply _)

end ClassicalFPP.SectionFive.Chamber
