import ClassicalFPP.SectionFourCentralLinearLeviCoordinates
import ClassicalFPP.SectionFourPlaneRationalRealAction
import ClassicalFPP.ComplexPointFamily

/-! Evaluation on the actual orthogonal blocks of the original inducing group. -/

noncomputable section

open LieAlgebra Matrix Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.OrdinaryInduction
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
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

local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "O" => ℂ ⊗[ℝ] O₀
local notation "F" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "C" => centralLinearLeviCoordinates s hs hpos η hη hlen hform

/-- The actual orthogonal plane obtained by evaluating a real point of the
original compact inducing group and taking its prescribed plane block. -/
def centralOrdinary_realPoint_planeCompactElement
    (p : O₀ →ₐ[ℝ] ℝ) (q : LinearLeviPlaneIndices (F)) : planeOriginalPlaneCompact := by
  let e := (C).planeIndex q
  let Q₀ := ((C).points ℝ p q.val).val
  let Q₁ := Q₀.submatrix e e
  have hQ₀ : Q₀.transpose * Q₀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp ((C).points ℝ p q.val).property
  have hQ₁ : Q₁.transpose * Q₁ = 1 := by
    let R := Matrix.reindexRingEquiv ℝ e.symm
    have h := congrArg R hQ₀
    rw [map_mul, map_one] at h
    exact h
  let g₀ : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    ⟨Q₁, Q₁.transpose, mul_eq_one_comm.mp hQ₁, hQ₁⟩
  exact ⟨g₀,
    (mem_typeAGeneralLinearOrthogonalSubgroup g₀).mpr ((Matrix.mem_orthogonalGroup_iff' _ _).mpr hQ₁)⟩


private def planeOrthogonalReindex {J : Type} [Fintype J] [DecidableEq J]
    (e : Fin 2 ≃ J) : Matrix.orthogonalGroup J ℝ ≃* Matrix.orthogonalGroup (Fin 2) ℝ := by
  let R := Matrix.reindexRingEquiv ℝ e.symm
  have h (Q : Matrix J J ℝ) : R Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ↔
      Q ∈ Matrix.orthogonalGroup J ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff', Matrix.mem_orthogonalGroup_iff']
    change R Q.transpose * R Q = 1 ↔ Q.transpose * Q = 1
    rw [← map_mul, ← map_one R]
    exact R.injective.eq_iff
  refine MulEquiv.ofBijective
    ((R.toMulEquiv.toMonoidHom.comp (Matrix.orthogonalGroup J ℝ).subtype).codRestrict
      _ (fun Q ↦ (h Q.val).mpr Q.property)) ⟨?_, ?_⟩
  · intro Q P hQP
    exact Subtype.ext (R.injective (congrArg Subtype.val hQP))
  · intro Q
    refine ⟨⟨R.symm Q.val, (h _).mp ?_⟩, ?_⟩
    · simpa only [R.apply_symm_apply] using Q.property
    · exact Subtype.ext (R.apply_symm_apply _)

private def planeOrthogonalMatrixEquiv :
    Matrix.orthogonalGroup (Fin 2) ℝ ≃* planeOriginalPlaneCompact := by
  let f := typeAOrthogonalToGeneralLinear (Fin 2)
  change Matrix.orthogonalGroup (Fin 2) ℝ ≃* f.range
  exact MulEquiv.ofBijective (f.codRestrict f.range (fun a ↦ ⟨a, rfl⟩))
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun g : f.range ↦ g.val.val) h),
      fun a ↦ by
        obtain ⟨b, hb⟩ := a.property
        exact ⟨b, Subtype.ext hb⟩⟩

/-- The original compact inducing group projects onto the product of the
orthogonal groups of all its chosen degree-two planes. -/
def centralOrdinaryRealPlaneCompactBlocks :
    WithConv (O₀ →ₐ[ℝ] ℝ) →* (LinearLeviPlaneIndices F → planeOriginalPlaneCompact) :=
  MonoidHom.pi (fun q ↦
    ((planeOrthogonalReindex ((C).planeIndex q)).trans planeOrthogonalMatrixEquiv).toMonoidHom.comp
      ((Pi.evalMonoidHom _ q.val).comp (centralOrdinaryCompactFiberPointsMulEquiv s hs ℝ).toMonoidHom))

theorem centralOrdinaryRealPlaneCompactBlocks_apply
    (p : WithConv (O₀ →ₐ[ℝ] ℝ)) (q : LinearLeviPlaneIndices F) :
    centralOrdinaryRealPlaneCompactBlocks hs hpos η hη hlen hform p q =
      centralOrdinary_realPoint_planeCompactElement hs hpos η hη hlen hform p.ofConv q := by
  apply Subtype.ext
  apply Units.ext
  rfl

theorem centralOrdinaryRealPlaneCompactBlocks_surjective :
    Function.Surjective (centralOrdinaryRealPlaneCompactBlocks hs hpos η hη hlen hform) := by
  classical
  intro g
  let f (q : LinearLeviPlaneIndices F) :=
    (planeOrthogonalReindex ((C).planeIndex q)).trans planeOrthogonalMatrixEquiv
  let a : centralOrdinaryCompactFiberGroups s hs ℝ :=
    fun q ↦ if h : Fintype.card (F q) = 2 then (f ⟨q, h⟩).symm (g ⟨q, h⟩) else 1
  let e := centralOrdinaryCompactFiberPointsMulEquiv s hs ℝ
  refine ⟨e.symm a, ?_⟩
  funext q
  change f q ((e (e.symm a)) q.val) = g q
  rw [e.apply_symm_apply]
  change f q (if h : Fintype.card (F q.val) = 2 then
      (f ⟨q.val, h⟩).symm (g ⟨q.val, h⟩) else 1) = _
  rw [dif_pos q.property]
  exact (f q).apply_symm_apply _

/-- Rational evaluation on a prescribed plane agrees with the action of
its actual real compact block. -/
theorem centralOrdinary_realPoint_planeCompactAction
    (p : O₀ →ₐ[ℝ] ℝ) (q : LinearLeviPlaneIndices (F))
    (k : ℕ) (hk : 0 < k) :
    atPoint ((complexPoint O₀ p).comp ((C).compact q).toAlgHom) (planeDiscreteRationalCompact k hk) =
      planeDiscreteCompactAction k hk
        (centralOrdinary_realPoint_planeCompactElement hs hpos η hη hlen hform p q) := by
  let e := (C).planeIndex q
  let Q₀ := ((C).points ℝ p q.val).val
  let Q₁ := Q₀.submatrix e e
  let g := centralOrdinary_realPoint_planeCompactElement hs hpos η hη hlen hform p q
  let pC := complexPoint O₀ p
  have hconst (M : Matrix (Fin 2) (Fin 2) ℂ) :
      (M.map (algebraMap ℂ O)).map pC = M := by
    ext i j
    exact pC.commutes (M i j)
  have hentries : ((((C).matrix q.val).map
      (Algebra.TensorProduct.includeRight : O₀ →ₐ[ℝ] O)).submatrix e e).map pC =
      planeDiscreteCompactMatrix g := by
    have hm := (C).points_matrix ℝ p q.val
    ext i j
    change pC ((1 : ℂ) ⊗ₜ[ℝ] (C).matrix q.val (e i) (e j)) = (Q₁ i j : ℂ)
    rw [complexPoint_tmul, one_mul]
    exact congrArg (fun M : Matrix (F q.val) (F q.val) ℝ ↦ (M (e i) (e j) : ℂ)) hm
  have hM := congrArg (fun M : Matrix (Fin 2) (Fin 2) O ↦ M.map pC) ((C).compact_matrix q)
  rw [Matrix.map_mul, Matrix.map_mul, hconst, hconst, hentries] at hM
  exact planeRationalCompact_atPoint_realAction k hk _ g hM

end ClassicalFPP.SectionFour
