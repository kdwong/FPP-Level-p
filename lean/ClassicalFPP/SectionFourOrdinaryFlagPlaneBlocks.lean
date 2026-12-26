import ClassicalFPP.SectionFourOrdinaryFlagGradedBlocks
import ClassicalFPP.SectionFourCentralLinearLeviCoordinates
import ClassicalFPP.SectionFourCentralOrdinaryLineCharacters
import ClassicalFPP.SectionFourPlaneProductAction
import ClassicalFPP.RealMatrixDetSign
import ClassicalFPP.ComplexPointFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages

/-! The prescribed plane and line representation of the actual real
ordinary flag parabolic. -/

noncomputable section

open LieAlgebra Matrix Langlands.RealCoveringGroups
open ClassicalFPP.OrdinaryInduction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n s datum b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + datum + b = n)
    (hform : ∀ i, η i = if i.val < s + datum then 1 else if i.val < s + datum + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "F" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "I" => LinearLeviPlaneIndices F
local notation "C" => centralLinearLeviCoordinates s hs hpos η hη hlen hform
local notation "c₀" => centralRealCartanChange s hs

variable (datum : OrdinaryInduction.SRV.InductionGeometry
      (centralOriginalCartanGeometry s hs hpos η hη hlen hform)
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
      (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
    (x : centralSplitFunctions s hs)
    (hx : datum.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)

local notation "Pᵣ" => centralRealSplitFlagParabolic hs x.val

include hpos η hη hlen hform datum hx

/-- The block of the actual parabolic acting on the prescribed positive
graded quotient, expressed in the indices of the original Levi factor. -/
def centralOrdinaryFlagFiberBlock (q : Fin (n - s)) :
    Pᵣ →* Matrix.GeneralLinearGroup (F q) ℝ :=
  let e := centralOrdinaryFlagGradeEquiv hs hpos η hη hlen hform datum x hx q
  (Units.map (Matrix.reindexRingEquiv ℝ e.symm).toMonoidHom).comp
    (centralFlagGradeGeneralLinear hs x.val (x.val (centralSplitAxisRepresentative s q)))

theorem centralOrdinaryFlagFiberBlock_matrix (q : Fin (n - s)) (p : Pᵣ) :
    (centralOrdinaryFlagFiberBlock hs hpos η hη hlen hform datum x hx q p).val =
      (((c₀)⁻¹).val * p.val.val * (c₀).val).submatrix
        (fun i : F q ↦ Sum.inl i.val) (fun i : F q ↦ Sum.inl i.val) := by
  let e := centralOrdinaryFlagGradeEquiv hs hpos η hη hlen hform datum x hx q
  change Matrix.submatrix
    (centralFlagGradeGeneralLinear hs x.val (x.val (centralSplitAxisRepresentative s q)) p).val e e = _
  rw [centralFlagGradeGeneralLinear_matrix]
  rfl

/-- At an original compact point, the flag quotient matrix is the
evaluation of the corresponding rational fiber matrix. -/
theorem centralOrdinaryFlagFiberBlock_compact (q : Fin (n - s)) (p : Pᵣ)
    (a : centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ] ℝ)
    (hp : p.val.val = centralOriginalOrdinaryCompactPointMatrix s hs ℝ a) :
    (centralOrdinaryFlagFiberBlock hs hpos η hη hlen hform datum x hx q p).val =
      ((C).points ℝ a q).val := by
  rw [centralOrdinaryFlagFiberBlock_matrix, hp]
  change _ = centralOriginalOrdinaryCompactPointFiberMatrix s hs ℝ a q
  let A := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  have hinv : ((((c₀)⁻¹).val).map (algebraMap ℝ A)).map a = ((c₀)⁻¹).val := by
    ext i datum
    exact a.commutes _
  have hC : (((c₀).val).map (algebraMap ℝ A)).map a = (c₀).val := by
    ext i datum
    exact a.commutes _
  change _ =
    (((((c₀)⁻¹).val).map (algebraMap ℝ A) * centralOriginalOrdinaryGenericMatrix s hs *
      ((c₀).val).map (algebraMap ℝ A)).map a).submatrix
        (fun i : F q ↦ Sum.inl i.val) (fun i : F q ↦ Sum.inl i.val)
  rw [Matrix.map_mul, Matrix.map_mul, hinv, hC]
  rfl

/-- The prescribed degree-two inducing planes, obtained from the
actual flag quotient maps. -/
def centralOrdinaryFlagPlaneBlocks : Pᵣ →* (I → Matrix.GeneralLinearGroup (Fin 2) ℝ) :=
  MonoidHom.pi (fun q ↦
    (Units.map (Matrix.reindexRingEquiv ℝ ((C).planeIndex q).symm).toMonoidHom).comp
      (centralOrdinaryFlagFiberBlock hs hpos η hη hlen hform datum x hx q.val))

theorem centralOrdinaryFlagPlaneBlocks_matrix (q : I) (p : Pᵣ) :
    (centralOrdinaryFlagPlaneBlocks hs hpos η hη hlen hform datum x hx p q).val =
      (((c₀)⁻¹).val * p.val.val * (c₀).val).submatrix
        (fun i ↦ Sum.inl ((C).planeIndex q i).val)
        (fun i ↦ Sum.inl ((C).planeIndex q i).val) := by
  change Matrix.submatrix (centralOrdinaryFlagFiberBlock hs hpos η hη hlen hform datum x hx q.val p).val
    ((C).planeIndex q) ((C).planeIndex q) = _
  rw [centralOrdinaryFlagFiberBlock_matrix]
  rfl

/-- On a line in the prescribed subset the coefficient is the sign of
the actual one-dimensional graded-quotient action. -/
def centralOrdinaryFlagLineSigns
    (S : Finset (centralOrdinaryLineIndices (n := n) s)) : Pᵣ →* ℂˣ :=
  ∏ q ∈ S, (MatrixNormalization.detSignCharacter (n := F q.val)).comp
    (centralOrdinaryFlagFiberBlock hs hpos η hη hlen hform datum x hx q.val)

/-- The sign of an actual one-dimensional flag quotient on the compact
intersection is the evaluated rational sign character of that line. -/
theorem centralOrdinaryFlagLineSign_compact
    (q : centralOrdinaryLineIndices (n := n) s) (p : Pᵣ)
    (a : centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ] ℝ)
    (hp : p.val.val = centralOriginalOrdinaryCompactPointMatrix s hs ℝ a) :
    (MatrixNormalization.detSignCharacter
      (centralOrdinaryFlagFiberBlock hs hpos η hη hlen hform datum x hx q.val p) : ℂ) =
      ClassicalFPP.complexPoint _ a (centralOrdinaryLineCharacter s hs q : O) := by
  let A := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let i := centralOrdinaryLineAxis s hs q
  letI : Unique (F q.val) := ⟨⟨i⟩, centralOrdinaryLineAxis_unique s hs q⟩
  have hi : (default : F q.val) = i := centralOrdinaryLineAxis_unique s hs q _
  let z := ((C).points ℝ a q.val).val i i
  let f := ClassicalFPP.complexPoint A a
  have hf : f (centralOrdinaryLineCharacter s hs q : O) = (z : ℂ) := by
    change f (centralOrdinaryComplexFiberCoefficient s hs q.val i i) = _
    rw [centralOrdinaryComplexFiberCoefficient_baseChange]
    change f ((1 : ℂ) ⊗ₜ[ℝ] centralOrdinaryRealFiberCoefficient s hs q.val i i) = _
    rw [ClassicalFPP.complexPoint_tmul, one_mul]
    exact congrArg (fun Q : Matrix (F q.val) (F q.val) ℝ ↦ (Q i i : ℂ))
      ((C).points_matrix ℝ a q.val)
  have hsq : (z : ℂ) ^ 2 = 1 := by
    rw [← hf, ← map_pow, centralOrdinaryLineCharacter_square, map_one]
  have hz : z ^ 2 = 1 := by exact_mod_cast hsq
  rw [MatrixNormalization.detSignCharacter_apply, centralOrdinaryFlagFiberBlock_compact
    hs hpos η hη hlen hform datum x hx q.val p a hp, Matrix.det_unique, hi]
  change (SignType.sign z : ℂ) = f (centralOrdinaryLineCharacter s hs q : O)
  rw [hf]
  rcases sq_eq_one_iff.mp hz with h | h <;> simp [h]

/-- The representation of the actual parabolic before multiplication by
the Haar half-density and the continuous determinant parameter. -/
def centralOrdinaryFlagProjectiveAction
    (S : Finset (centralOrdinaryLineIndices (n := n) s)) :
    Representation ℂ Pᵣ (planeProductFunctions I) :=
  scalarCharacterTwist (centralOrdinaryFlagLineSigns hs hpos η hη hlen hform datum x hx S)
    (planeProductAction.comp (centralOrdinaryFlagPlaneBlocks hs hpos η hη hlen hform datum x hx))

end ClassicalFPP.SectionFour
