import ClassicalFPP.SectionFourOrdinaryFlagComparison
import ClassicalFPP.SectionFourTrivialParabolicGroup
import ClassicalFPP.SectionFourMovingBlockParabolicGroup

/-! The differential of the real Levi retraction in the ordinary flag. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "C" => centralRealCartanChange s hs
local notation "Φ" => centralRealSplitCoordinates s hs
local notation "Ax" => Fin n ⊕ Fin n

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- Real symplectic tangents in the orthogonal mixed defining frame. -/
def centralRealSplitFrameLieEquiv : spR ≃ₗ⁅ℝ⁆ spR :=
  SectionSix.orthogonalFormCongruence (Matrix.J (Fin n) ℝ) (Matrix.J (Fin n) ℝ) (C).val
    (invertibleOfLeftInverse (C).val ((C)⁻¹).val (congrArg Subtype.val (inv_mul_cancel (C))))
    (SymplecticGroup.mem_iff'.mp (C).property)

theorem centralRealSplitFrameLieEquiv_matrix (Y : spR) :
    (centralRealSplitFrameLieEquiv hs Y).val = ((C)⁻¹).val * Y.val * (C).val :=
  SectionSix.orthogonalFormCongruence_val_of_inverse (Matrix.J (Fin n) ℝ) (Matrix.J (Fin n) ℝ) (C).val
    (invertibleOfLeftInverse (C).val ((C)⁻¹).val (congrArg Subtype.val (inv_mul_cancel (C))))
    (SymplecticGroup.mem_iff'.mp (C).property) ((C)⁻¹).val
    (congrArg Subtype.val (inv_mul_cancel (C))) Y

/-- Conjugation to the mixed frame takes the real form of the chosen
ordinary parabolic onto the Lie algebra of the signed real flag. -/
def centralOrdinaryRealParabolicMixedLieEquiv
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x) :
    J.outerRealParabolic ≃ₗ⁅ℝ⁆ lemma47SplitParabolicMatrixLie (S := ℝ) x.val := by
  let P := lemma47SplitParabolicMatrixLie (S := ℝ) x.val
  let A := centralRealSplitFrameLieEquiv hs
  have hA (Y : spR) : Y ∈ J.outerRealParabolic ↔ A Y ∈ P := by
    change (1 : ℂ) ⊗ₜ[ℝ] Y ∈ J.data.outer.parabolicData.parabolic ↔ A Y ∈ P
    rw [centralOrdinaryParabolic_eq_splitFlag hs hpos mu hmu hlen hform J x hx,
      centralSplitParabolic_realMatrix hs x.val Y]
    change _ ↔ (A Y).val.BlockTriangular _
    rw [centralRealSplitFrameLieEquiv_matrix]
  let F := A.toLieHom.comp J.outerRealParabolic.incl
  let f : J.outerRealParabolic →ₗ⁅ℝ⁆ P :=
    { toLinearMap := F.toLinearMap.codRestrict P.toSubmodule (fun Y ↦ (hA Y.val).mp Y.property)
      map_lie' := fun {Y Z} ↦ Subtype.ext (F.map_lie Y Z) }
  apply LieEquiv.ofBijective f
  constructor
  · intro Y Z h
    exact Subtype.ext (A.injective (congrArg Subtype.val h))
  · intro Y
    have h : A (A.symm Y.val) ∈ P := (A.apply_symm_apply Y.val).symm ▸ Y.property
    exact ⟨⟨A.symm Y.val, (hA _).mpr h⟩, Subtype.ext (A.apply_symm_apply Y.val)⟩

theorem centralOrdinaryRealParabolicMixedLieEquiv_apply
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (Y : J.outerRealParabolic) :
    (centralOrdinaryRealParabolicMixedLieEquiv hs hpos mu hmu hlen hform J x hx Y).val =
      centralRealSplitFrameLieEquiv hs Y.val := rfl

/-- In the mixed defining coordinates the projection in the chosen
ordinary datum retains exactly the entries between equal split grades. -/
theorem centralOrdinaryLeviProjection_matrix
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (Z : J.data.outer.parabolicData.parabolic) (i k : Ax) :
    ((Φ) (J.data.outer.parabolicData.projection Z).val).val i k =
      if OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val i =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val k
      then ((Φ) Z.val).val i k else 0 := by
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val
  let H := J.ordinaryGrading
  let A := (Φ) H.val
  let L := J.data.outer.parabolicData.projection Z
  have hA : A.val = Matrix.diagonal (fun p ↦ (w p : ℂ)) := by
    change ((Φ) J.ordinaryGrading.val).val = _
    rw [hx, centralRealSplitCoordinates_split, Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
    congr
    funext p
    cases p <;> simp [w, OrdinaryInduction.splitDiagonalWeights]
  have hweight (Y : g) (z : ℂ) (hy : ⁅H.val, Y⁆ = z • Y) :
      ((w i : ℂ) - (w k : ℂ)) * ((Φ) Y).val i k = z * ((Φ) Y).val i k := by
    have h := congrArg (fun v : g ↦ ((Φ) v).val i k) hy
    simp only [LieEquiv.map_lie, map_smul] at h
    change (A.val * ((Φ) Y).val - ((Φ) Y).val * A.val) i k = z * ((Φ) Y).val i k at h
    rw [hA, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      mul_comm (((Φ) Y).val i k) (w k : ℂ), ← sub_mul] at h
    exact h
  have hL : ⁅H.val, L.val⁆ = 0 := by
    exact (congrArg (fun p : LieSubalgebra ℂ g ↦ L.val ∈ p) J.ordinaryGrading_levi).mpr L.property
  by_cases h : w i = w k
  · rw [if_pos h]
    let Y := Z - LieSubalgebra.inclusion J.levi_le_outer L
    have hY : Y.val ∈ positiveRootSubalgebra (G).cartan H := by
      apply (J.outer_kernel Y).mp
      change J.data.outer.parabolicData.projection (Z - LieSubalgebra.inclusion J.levi_le_outer L) = 0
      rw [map_sub, J.outer_retraction, sub_self]
    have hvanish (V : g) (hV : V ∈ positiveRootSubalgebra (G).cartan H) : ((Φ) V).val i k = 0 := by
      change V ∈ (positiveRootSubalgebra (G).cartan H).toSubmodule at hV
      simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule] at hV
      induction hV using Submodule.iSup_induction' with
      | zero => rw [map_zero]; rfl
      | add U V _ _ hU hV =>
        rw [map_add]
        change ((Φ) U).val i k + ((Φ) V).val i k = 0
        rw [hU, hV, add_zero]
      | mem z V hV =>
        induction hV using Submodule.iSup_induction' with
        | zero => rw [map_zero]; rfl
        | add U V _ _ hU hV =>
          rw [map_add]
          change ((Φ) U).val i k + ((Φ) V).val i k = 0
          rw [hU, hV, add_zero]
        | mem hz V hV =>
          have hVw := IsKilling.lie_eq_smul_of_mem_rootSpace hV H
          have hh := hweight V (z H) hVw
          rw [h, sub_self, zero_mul] at hh
          exact (mul_eq_zero.mp hh.symm).resolve_left (fun he ↦ (ne_of_gt hz) (congrArg Complex.re he))
    have hz := hvanish Y.val hY
    change ((Φ) (Z.val - L.val)).val i k = 0 at hz
    rw [map_sub] at hz
    change ((Φ) Z.val).val i k - ((Φ) L.val).val i k = 0 at hz
    exact (sub_eq_zero.mp hz).symm
  · rw [if_neg h]
    have hh := hweight L.val 0 (by simpa only [zero_smul] using hL)
    rw [zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr fun he ↦ h (Complex.ofReal_inj.mp he))

/-- The Levi retraction on the real flag parabolic, with its values in the
Levi written in the mixed frame. -/
def centralRealSplitFlagLeviRetraction (x : Fin n → ℝ) :
    centralRealSplitFlagParabolic hs x →*
      ↥(symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x)) :=
  (splitFlagLeviRetraction x).comp
    (((MulAut.conj ((C)⁻¹)).toMonoidHom.comp (centralRealSplitFlagParabolic hs x).subtype).codRestrict
      (symplecticSplitFlagParabolic x) (fun p ↦ p.property))

/-- On a real parabolic curve the differential of the actual Levi retraction,
written in the mixed defining matrices and extended to complex scalars,
is the prescribed ordinary Levi projection. -/
theorem centralRealSplitFlagLeviRetraction_diff_ordinary
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (f : ℝ → centralRealSplitFlagParabolic hs x.val) (t : ℝ) (Y : J.outerRealParabolic)
    (hY : HasDerivAt (fun u ↦ ((C)⁻¹).val * (f u).val.val * (C).val)
      (((C)⁻¹).val * Y.val.val * (C).val) t) :
    let Z : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    ∃ B : Matrix Ax Ax ℝ,
      HasDerivAt (fun u ↦ (centralRealSplitFlagLeviRetraction hs x.val (f u)).val.val) B t ∧
        B.map Complex.ofRealHom = ((Φ) (J.data.outer.parabolicData.projection Z).val).val := by
  let Z : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
  let A := ((C)⁻¹).val * Y.val.val * (C).val
  let g₀ (u : ℝ) : symplecticSplitFlagParabolic x.val :=
    ⟨MulAut.conj ((C)⁻¹) (f u).val, (f u).property⟩
  have hg (u : ℝ) : (g₀ u).val.val = ((C)⁻¹).val * (f u).val.val * (C).val := by
    change ((C)⁻¹).val * (f u).val.val * (((C)⁻¹)⁻¹).val = _
    rw [inv_inv]
  have hA : A.BlockTriangular (fun i ↦ -(OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val i)) := by
    apply (centralSplitParabolic_realMatrix hs x.val Y.val).mp
    rw [← centralOrdinaryParabolic_eq_splitFlag hs hpos mu hmu hlen hform J x hx]
    exact Y.property
  have hAC : A ∈ spR := by
    change ((C)⁻¹).val * Y.val.val * (C).val ∈ spR
    rw [← centralRealSplitFrameLieEquiv_matrix hs Y.val]
    exact (centralRealSplitFrameLieEquiv hs Y.val).property
  let U : lemma47SplitParabolicMatrixLie (S := ℝ) x.val := ⟨⟨A, hAC⟩, hA⟩
  let B := (lemma47SplitLeviProjection x.val U).val.val
  refine ⟨B, splitFlagLeviRetraction_hasDerivAt x.val g₀ t U (by simpa only [hg] using hY), ?_⟩
  have hmat : ((Φ) Z.val).val = A.map Complex.ofRealHom := by
    change ((Φ) ((1 : ℂ) ⊗ₜ[ℝ] Y.val)).val = _
    rw [centralRealSplitCoordinates_matrix, symplecticComplexification_tmul, one_smul]
    change ((C)⁻¹).val.map Complex.ofRealHom * Y.val.val.map Complex.ofRealHom *
      (C).val.map Complex.ofRealHom = A.map Complex.ofRealHom
    rw [Matrix.map_mul, Matrix.map_mul]
  ext i k
  rw [centralOrdinaryLeviProjection_matrix hs hpos mu hmu hlen hform J x hx Z i k, hmat]
  change (Complex.ofRealHom (if _ then A i k else 0)) = _
  split <;> simp only [Matrix.map_apply, map_zero, *]

end ClassicalFPP.SectionFour
