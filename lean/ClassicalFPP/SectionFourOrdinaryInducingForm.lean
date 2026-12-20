import ClassicalFPP.OrdinaryDiscretePlaneTensorForm
import ClassicalFPP.OrdinaryRealLeviProjection
import ClassicalFPP.SectionFourCentralLinearLeviCoordinates
import ClassicalFPP.SectionFourCentralOrdinaryLineCharacters
import ClassicalFPP.SectionFourPlaneDiscreteSeriesUnitarity

/-! The inducing form of the central ordinary datum on its real tangents. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open ClassicalFPP.RationalComodule ClassicalFPP.OrdinaryInduction
open scoped TensorProduct ComplexConjugate Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : Module ℝ planeDiscreteCarrier :=
  Module.restrictScalars ℝ ℂ planeDiscreteCarrier
private local instance : IsScalarTower ℝ ℂ planeDiscreteCarrier :=
  IsScalarTower.restrictScalars ℝ ℂ planeDiscreteCarrier

private theorem planeDiscrete_realMatrix_skew (k : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (v w : planeDiscreteCarrier) :
    let D := planeDiscreteLieAction k (planeTracelessProjection (M.map (algebraMap ℝ ℂ)))
    planeDiscretePairing k (D v) w + planeDiscretePairing k v (D w) = 0 := by
  let e := LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin 2) (Fin 2) ℝ)
  have h := planeDiscrete_realLie_skew k (e.symm M) v w
  change planeDiscretePairing k
      (planeDiscreteLieAction k (planeTracelessProjection
        (generalLinearMatrixLieEquiv (I := Fin 2) ((1 : ℂ) ⊗ₜ[ℝ] e.symm M))) v) w +
    planeDiscretePairing k v
      (planeDiscreteLieAction k (planeTracelessProjection
        (generalLinearMatrixLieEquiv (I := Fin 2) ((1 : ℂ) ⊗ₜ[ℝ] e.symm M))) w) = 0 at h
  rw [generalLinearMatrixLieEquiv_tmul, one_smul,
    show LieGroups.unitsLieAlgebraEquiv (e.symm M) = M from e.apply_symm_apply M] at h
  exact h

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "F" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos η hη hlen hform
local notation "C" => centralLinearLeviCoordinates s hs hpos η hη hlen hform
local notation "plane" => LinearLeviCoordinates.plane (F) (P) (C)

private theorem centralOrdinary_plane_skew_of_real
    (U : (G).levi) (W : LieAlgebra.Symplectic.sp (Fin n) ℝ)
    (hW : U.val = (1 : ℂ) ⊗ₜ[ℝ] W)
    (q : LinearLeviPlaneIndices (F)) (v w : planeDiscreteCarrier) :
    planeDiscretePairing 2 (planeDiscreteLieAction 2 (plane q U) v) w +
      planeDiscretePairing 2 v (planeDiscreteLieAction 2 (plane q U) w) = 0 := by
  let E := centralRealOrdinaryLeviFiberLieEquiv s hs
  let M := (centralRealCartanChange s hs)⁻¹.val * W.val * (centralRealCartanChange s hs).val
  have hM : (centralRealSplitCoordinates s hs U.val).val = M.map (algebraMap ℝ ℂ) := by
    rw [hW, centralRealSplitCoordinates_matrix, symplecticComplexification_tmul, one_smul]
    dsimp only [M]
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  let A := E.symm U
  have hA := centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs A
  rw [show E A = U from E.apply_symm_apply U] at hA
  have hF : centralOrdinaryCompactFiberAssembly s hs A =
      (M.map (algebraMap ℝ ℂ)).toBlocks₁₁ := by
    have h := congrArg (fun Z : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ Z.val.toBlocks₁₁) hA
    rw [show (centralRealSplitCoordinates s hs U.val).val = _ from hM] at h
    exact h.symm
  let e := (C).planeIndex q
  let f (i : Fin 2) : Fin n ⊕ Fin n := Sum.inl (e i).val
  let Mq := M.submatrix f f
  have hq : (A q.val).submatrix e e = Mq.map (algebraMap ℝ ℂ) := by
    ext i j
    have he := congrFun (congrFun (centralOrdinaryCompactFiberAssembly_submatrix s hs A q.val)
      (e i)) (e j)
    rw [hF] at he
    exact he.symm
  have hplane : plane q U = planeTracelessProjection (Mq.map (algebraMap ℝ ℂ)) := by
    change planeTracelessProjection ((A q.val).submatrix e e) = _
    rw [hq]
  rw [hplane]
  exact planeDiscrete_realMatrix_skew 2 Mq v w

/-- The positive form on the prescribed inducing coefficient is
skew-invariant on every projected real tangent. Its compact
invariance follows at points where the plane forms are invariant. -/
theorem centralOrdinary_exists_positiveInducingForm
    (J : SRV.InductionGeometry (G) O T) (Z : PairModule.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2) (plane) (C).compact
      (centralOrdinarySubsetSign s hs S)) :
    ∃ B : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ,
      B.IsSymm ∧ (∀ v ≠ 0, 0 < (B v v).re) ∧
      (∀ p : O →ₐ[ℂ] ℂ,
        (∀ i v w, planeDiscretePairing 2
          (atPoint (p.comp ((C).compact i).toAlgHom) (planeDiscreteRationalCompact 2 (by decide)) v)
          (atPoint (p.comp ((C).compact i).toAlgHom) (planeDiscreteRationalCompact 2 (by decide)) w) =
          planeDiscretePairing 2 v w) →
        ∀ v w, B (atPoint p Z.coaction v) (atPoint p Z.coaction w) = B v w) ∧
      ∀ Y : J.outerRealParabolic,
        let X : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
        let U := J.data.outer.parabolicData.projection X
        ∀ v w, B (Z.action U v) w + B v (Z.action U w) = 0 := by
  obtain ⟨B, hsym, hposB, _, hcompact, hlie⟩ :=
    R.exists_positiveForm_of_plane_forms (fun _ ↦ by decide)
  refine ⟨B, hsym, hposB, ?_, ?_⟩
  · intro p hp
    apply hcompact p _ hp
    have hsq := congrArg p (centralOrdinarySubsetSign_square s hs S)
    rw [map_pow, map_one, sq_eq_one_iff] at hsq
    rcases hsq with h | h <;> simp [h]
  · intro Y X U
    have hreal : ∃ W : LieAlgebra.Symplectic.sp (Fin n) ℝ,
        U.val = (1 : ℂ) ⊗ₜ[ℝ] W := J.outerProjection_exists_real Y
    obtain ⟨W, hW⟩ := hreal
    exact hlie U (fun q v w ↦ centralOrdinary_plane_skew_of_real
      hs hpos η hη hlen hform U W hW q v w)

end ClassicalFPP.SectionFour
