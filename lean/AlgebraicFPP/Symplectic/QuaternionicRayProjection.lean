import AlgebraicFPP.Symplectic.QuaternionicRealValue
import ClassicalFPP.SectionFiveQuaternionicFamilyParabolic
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLevi
import ClassicalFPP.SectionFiveQuaternionicOrdinaryProjection

/-! The eigenspace blocks of a quaternionic split element and projection onto its Levi algebra. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 720000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive.QuaternionicRay

attribute [local instance 100] LieRing.ofAssociativeRing

variable (s m : ℕ)
local notation "A₀" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "Φ" => (quaternionicSymplecticComplexification ε
  (signaturePlaneSign_square _ _)).trans (quaternionicOrdinaryCanonicalLieEquiv s m)
local notation "H" d:arg => ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d)
local notation "weights" => quaternionicOrdinaryCanonicalSplitWeights s m
local notation "w" => quaternionicOrdinaryCanonicalSplitEigenvalues s m

theorem splitMatrix (d : Fin s → ℝ) :
    (Φ (H d)).val = Matrix.diagonal (fun i ↦ (w d i : ℂ)) :=
  (congrArg (fun X ↦ (quaternionicOrdinaryCanonicalLieEquiv s m X).val)
    (quaternionicSymplecticComplexification_real ε (signaturePlaneSign_square _ _)
      (quaternionicResidualSplitElement s m d))).trans
      (quaternionicOrdinaryCanonicalLieEquiv_split s m d)

theorem splitLie (d : Fin s → ℝ) (v : g) (i j : A₀ ⊕ A₀) :
    (Φ ⁅H d, v⁆).val i j =
      ((w d i - w d j : ℝ) : ℂ) * (Φ v).val i j := by
  rw [(Φ).map_lie]
  change ((Φ (H d)).val * (Φ v).val -
    (Φ v).val * (Φ (H d)).val) i j = _
  rw [splitMatrix, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Complex.ofReal_sub]
  ring

theorem eigenEntry (d : Fin s → ℝ) (v : g) (r : ℝ)
    (hv : ⁅H d, v⁆ = (r : ℂ) • v) (i j : A₀ ⊕ A₀)
    (hne : w d i - w d j ≠ r) : (Φ v).val i j = 0 :=
  splitAdjointEigenvector_entry_eq_zero Φ (H d) (weights d) (splitLie s m d) v r hv i j hne

theorem parabolicCoordinates (d : Fin s → ℝ) (v : g) :
    v ∈ quaternionicResidualOrdinaryParabolic s m d ↔
      Φ v ∈ SectionFour.lemma47SplitParabolicMatrixLie (weights d) :=
  nonnegativeAdjoint_mem_iff_splitParabolicMatrix Φ (H d) (weights d) (splitLie s m d) v

theorem leviTransfer (d e : Fin s → ℝ)
    (hblock : ∀ i j : A₀ ⊕ A₀, w d i = w d j → w e i = w e j) :
    quaternionicResidualOrdinaryLevi s m d ≤ quaternionicResidualOrdinaryLevi s m e := by
  intro v hv
  have hcomm := quaternionicResidualOrdinaryLeviCanonicalEquiv_commutes s m d ⟨v, hv⟩
  have he : Commute (Φ v).val (Matrix.diagonal (fun i ↦ (w e i : ℂ))) := by
    apply (SectionFour.commute_realDiagonal_iff_support (w e) (Φ v).val).mpr
    intro i j hij
    exact (SectionFour.commute_realDiagonal_iff_support (w d) (Φ v).val).mp
      hcomm i j (fun h ↦ hij (hblock i j h))
  change ⁅H e, v⁆ = 0
  apply (Φ).injective
  refine ((Φ).map_lie (H e) v).trans (Eq.trans ?_ (map_zero Φ).symm)
  apply Subtype.ext
  change (Φ (H e)).val * (Φ v).val - (Φ v).val * (Φ (H e)).val = 0
  rw [splitMatrix]
  exact sub_eq_zero.mpr he.eq.symm

theorem radicalSupport (d : Fin s → ℝ) (v : g)
    (hv : v ∈ quaternionicResidualOrdinaryRadical s m d)
    (i j : A₀ ⊕ A₀) (hij : w d i ≤ w d j) : (Φ v).val i j = 0 := by
  let entry : Module.Dual ℂ g :=
    (Matrix.entryLinearMap ℂ ℂ i j).comp
      ((LieAlgebra.Symplectic.sp A₀ ℂ).incl.toLinearMap.comp (Φ).toLinearMap)
  have hle : (quaternionicResidualOrdinaryRadical s m d).toSubmodule ≤ entry.ker := by
    rw [quaternionicResidualOrdinaryRadical_eigenspaces]
    refine iSup_le fun r ↦ iSup_le fun hr v hv ↦ ?_
    exact eigenEntry s m d v r (Module.End.mem_eigenspace_iff.mp hv) i j (by linarith)
  exact hle hv

theorem projectionDifference (d : Fin s → ℝ)
    (v : quaternionicResidualOrdinaryParabolic s m d) :
    v.val - (quaternionicResidualOrdinaryLeviProjection s m d v).val ∈
      quaternionicResidualOrdinaryRadical s m d := by
  obtain ⟨z, u, hv⟩ := quaternionicResidualOrdinary_exists_split s m d v
  let zq : quaternionicResidualOrdinaryParabolic s m d :=
    ⟨z.val, adjointCentralizer_le_nonnegative (H d) z.property⟩
  let uq : quaternionicResidualOrdinaryParabolic s m d :=
    ⟨u.val, quaternionicResidualOrdinaryRadical_le_parabolic s m d u.property⟩
  have he : v = zq + uq := Subtype.ext hv
  have hp : quaternionicResidualOrdinaryLeviProjection s m d v = z := by
    rw [he, map_add, quaternionicResidualOrdinaryLeviProjection_left,
      (quaternionicResidualOrdinaryLeviProjection_kernel s m d uq).mpr u.property, add_zero]
  rw [hp, hv, add_sub_cancel_left]
  exact u.property

theorem projectionEntry (d : Fin s → ℝ)
    (v : quaternionicResidualOrdinaryParabolic s m d) (i j : A₀ ⊕ A₀) :
    (Φ (quaternionicResidualOrdinaryLeviProjection s m d v).val).val i j =
      if w d i = w d j then (Φ v.val).val i j else 0 := by
  by_cases hij : w d i = w d j
  · rw [if_pos hij]
    have hz := radicalSupport s m d _ (projectionDifference s m d v) i j (le_of_eq hij)
    change (Φ (v.val - (quaternionicResidualOrdinaryLeviProjection s m d v).val)).val i j = 0 at hz
    rw [map_sub] at hz
    exact (sub_eq_zero.mp hz).symm
  · rw [if_neg hij]
    exact (SectionFour.commute_realDiagonal_iff_support (w d) _).mp
      (quaternionicResidualOrdinaryLeviCanonicalEquiv_commutes s m d
        (quaternionicResidualOrdinaryLeviProjection s m d v)) i j hij

end ClassicalFPP.SectionFive.QuaternionicRay
