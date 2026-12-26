import ClassicalFPP.SectionFourOrdinaryFlagParameter
import ClassicalFPP.SectionFourOrdinaryFlagPlaneBlocks
import ClassicalFPP.SectionFourMovingIntermediateParabolic

/-! The inducing coefficient on real flags associated to the ordinary
flag. Its plane and line actions use the same actual Levi blocks. -/

noncomputable section

open LieAlgebra Matrix Langlands.RealCoveringGroups
open ClassicalFPP.OrdinaryInduction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "F" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "I" => LinearLeviPlaneIndices F
local notation "C" => centralLinearLeviCoordinates s hs hpos η hη hlen hform
local notation "c₀" => centralRealCartanChange s hs
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable (J : OrdinaryInduction.SRV.InductionGeometry
    (centralOriginalCartanGeometry s hs hpos η hη hlen hform)
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
    (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (y : centralSplitFunctions s hs)
    (hxy : ∀ a b, w x.val a = w x.val b ↔ w y.val a = w y.val b)

/-- Reordering the signed eigenspaces changes their grade labels but does
not change the defining indices in any prescribed inducing block. -/
def centralOrdinaryAssociatedFlagGradeEquiv (q : Fin (n - s)) :
    F q ≃ OrdinaryFlagGrade y.val (y.val (centralSplitAxisRepresentative s q)) :=
  (centralOrdinaryFlagGradeEquiv hs hpos η hη hlen hform J x hx q).trans
    (Equiv.subtypeEquivRight fun i ↦ hxy i (.inl (centralSplitAxisRepresentative s q)))

/-- The quotient action on a prescribed Levi block of an associated
flag, in its original defining coordinates. -/
def centralOrdinaryAssociatedFlagFiberBlock (q : Fin (n - s)) :
    centralRealSplitFlagParabolic hs y.val →* Matrix.GeneralLinearGroup (F q) ℝ :=
  let e := centralOrdinaryAssociatedFlagGradeEquiv hs hpos η hη hlen hform J x hx y hxy q
  (Units.map (Matrix.reindexRingEquiv ℝ e.symm).toMonoidHom).comp
    (centralFlagGradeGeneralLinear hs y.val (y.val (centralSplitAxisRepresentative s q)))

theorem centralOrdinaryAssociatedFlagFiberBlock_matrix (q : Fin (n - s))
    (p : centralRealSplitFlagParabolic hs y.val) :
    (centralOrdinaryAssociatedFlagFiberBlock hs hpos η hη hlen hform J x hx y hxy q p).val =
      (((c₀)⁻¹).val * p.val.val * (c₀).val).submatrix
        (fun i : F q ↦ Sum.inl i.val) (fun i : F q ↦ Sum.inl i.val) := by
  let e := centralOrdinaryAssociatedFlagGradeEquiv hs hpos η hη hlen hform J x hx y hxy q
  change Matrix.submatrix
    (centralFlagGradeGeneralLinear hs y.val (y.val (centralSplitAxisRepresentative s q)) p).val e e = _
  rw [centralFlagGradeGeneralLinear_matrix]
  rfl

/-- The real plane matrices on the prescribed two-dimensional quotients
of the associated flag. -/
def centralOrdinaryAssociatedFlagPlaneBlocks :
    centralRealSplitFlagParabolic hs y.val →* (I → Matrix.GeneralLinearGroup (Fin 2) ℝ) :=
  MonoidHom.pi fun q : I ↦
    (Units.map (Matrix.reindexRingEquiv ℝ ((C).planeIndex q).symm).toMonoidHom).comp
      (centralOrdinaryAssociatedFlagFiberBlock hs hpos η hη hlen hform J x hx y hxy q.val)

theorem centralOrdinaryAssociatedFlagPlaneBlocks_matrix (q : I)
    (p : centralRealSplitFlagParabolic hs y.val) :
    (centralOrdinaryAssociatedFlagPlaneBlocks hs hpos η hη hlen hform J x hx y hxy p q).val =
      (((c₀)⁻¹).val * p.val.val * (c₀).val).submatrix
        (fun i ↦ Sum.inl ((C).planeIndex q i).val)
        (fun i ↦ Sum.inl ((C).planeIndex q i).val) := by
  change Matrix.submatrix
    (centralOrdinaryAssociatedFlagFiberBlock hs hpos η hη hlen hform J x hx y hxy q.val p).val
    ((C).planeIndex q) ((C).planeIndex q) = _
  rw [centralOrdinaryAssociatedFlagFiberBlock_matrix]
  rfl

/-- The product of the determinant signs on the prescribed real lines
of the associated flag. -/
def centralOrdinaryAssociatedFlagLineSigns (S : Finset (centralOrdinaryLineIndices (n := n) s)) :
    centralRealSplitFlagParabolic hs y.val →* ℂˣ :=
  ∏ q ∈ S, (MatrixNormalization.detSignCharacter (n := F q.val)).comp
    (centralOrdinaryAssociatedFlagFiberBlock hs hpos η hη hlen hform J x hx y hxy q.val)

/-- The degree-two projective plane actions and the prescribed line
signs on an associated flag, with the continuous and modular characters
to be supplied by the normalized induction. -/
def centralOrdinaryAssociatedFlagProjectiveAction
    (S : Finset (centralOrdinaryLineIndices (n := n) s)) :
    Representation ℂ (centralRealSplitFlagParabolic hs y.val) (planeProductFunctions I) :=
  scalarCharacterTwist (centralOrdinaryAssociatedFlagLineSigns hs hpos η hη hlen hform J x hx y hxy S)
    (planeProductAction.comp (centralOrdinaryAssociatedFlagPlaneBlocks hs hpos η hη hlen hform J x hx y hxy))

/-- On an element common to the two flags, the actual plane and line
operators agree. In particular they agree on the entire common Levi,
including disconnected components. -/
theorem centralOrdinaryAssociatedFlagProjectiveAction_eq
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (p : centralRealSplitFlagParabolic hs y.val) (g : centralRealSplitFlagParabolic hs x.val)
    (h : p.val = g.val) :
    centralOrdinaryAssociatedFlagProjectiveAction hs hpos η hη hlen hform J x hx y hxy S p =
      centralOrdinaryFlagProjectiveAction hs hpos η hη hlen hform J x hx S g := by
  let B := centralOrdinaryAssociatedFlagFiberBlock hs hpos η hη hlen hform J x hx y hxy
  let D := centralOrdinaryFlagFiberBlock hs hpos η hη hlen hform J x hx
  have hb (q : Fin (n - s)) : B q p = D q g := by
    apply Units.ext
    simp only [B, D, centralOrdinaryAssociatedFlagFiberBlock_matrix, centralOrdinaryFlagFiberBlock_matrix, h]
  change
    (↑((∏ q ∈ S, MatrixNormalization.detSignCharacter.comp (B q.val)) p) : ℂ) •
      planeProductAction (fun q : I ↦ Units.map
        (Matrix.reindexRingEquiv ℝ ((C).planeIndex q).symm).toMonoidHom (B q.val p)) =
    (↑((∏ q ∈ S, MatrixNormalization.detSignCharacter.comp (D q.val)) g) : ℂ) •
      planeProductAction (fun q : I ↦ Units.map
        (Matrix.reindexRingEquiv ℝ ((C).planeIndex q).symm).toMonoidHom (D q.val g))
  simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply, hb]

include J hx hxy in
/-- The continuous determinant character has the same value on an
element common to the two associated flags. It uses the original split
parameter on the very same Levi blocks. -/
theorem centralOrdinaryAssociatedFlagParameterCharacter_eq
    (ν : Module.Dual ℂ (G).splitSpace)
    (p : centralRealSplitFlagParabolic hs y.val) (g : centralRealSplitFlagParabolic hs x.val)
    (h : p.val = g.val) :
    centralOrdinaryFlagParameterCharacter hs hpos η hη hlen hform y ν p =
      centralOrdinaryFlagParameterCharacter hs hpos η hη hlen hform x ν g := by
  let B := centralOrdinaryAssociatedFlagFiberBlock hs hpos η hη hlen hform J x hx y hxy
  let D := centralOrdinaryFlagFiberBlock hs hpos η hη hlen hform J x hx
  have hb (q : Fin (n - s)) : B q p = D q g := by
    apply Units.ext
    simp only [B, D, centralOrdinaryAssociatedFlagFiberBlock_matrix, centralOrdinaryFlagFiberBlock_matrix, h]
  have hlog (q : Fin (n - s)) :
      (centralFlagGradeLogAbsDet hs y.val (y.val (centralSplitAxisRepresentative s q)) p).toAdd =
        (centralFlagGradeLogAbsDet hs x.val (x.val (centralSplitAxisRepresentative s q)) g).toAdd := by
    calc
      _ = Real.log (B q p).val.det := centralFlagGradeLogAbsDet_reindex hs _ _ _
        (centralOrdinaryAssociatedFlagGradeEquiv hs hpos η hη hlen hform J x hx y hxy q)
      _ = Real.log (D q g).val.det := by rw [hb]
      _ = _ := (centralFlagGradeLogAbsDet_reindex hs _ _ _
        (centralOrdinaryFlagGradeEquiv hs hpos η hη hlen hform J x hx q)).symm
  apply Units.ext
  simp only [centralOrdinaryFlagParameterCharacter_apply, hlog]

end ClassicalFPP.SectionFour
