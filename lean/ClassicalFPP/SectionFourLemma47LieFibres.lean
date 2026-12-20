import ClassicalFPP.SectionFourLemma47ParabolicTangent

/-! Lie algebra factors on the eigenspaces of the real split element. -/

noncomputable section

open Matrix LieAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

section MatrixRestriction

variable {I S : Type*} [Fintype I] [DecidableEq I] [CommRing S]

/-- Matrices supported on equal split weights multiply on each split
eigenspace by ordinary multiplication of the restricted matrices. -/
theorem splitFibre_submatrix_mul_of_row_support (w : I → ℝ) (a : ℝ) (X Y : Matrix I I S)
    (hX : ∀ i, w i = a → ∀ j, w j ≠ a → X i j = 0) :
    (X * Y).submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) =
      X.submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) *
        Y.submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) := by
  classical
  ext i j
  change ∑ k, X i.val k * Y k j.val = ∑ k : {k // w k = a}, X i.val k.val * Y k.val j.val
  let U := Finset.univ.filter (fun k ↦ w k = a)
  have hU (k : I) : k ∈ U ↔ w k = a := by simp [U]
  calc
    (∑ k, X i.val k * Y k j.val) = ∑ k ∈ U, X i.val k * Y k j.val := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hk
      rw [hX i.val i.property k (fun he ↦ hk ((hU k).mpr he)), zero_mul]
    _ = ∑ k : {k // w k = a}, X i.val k.val * Y k.val j.val :=
      Finset.sum_subtype U hU (fun k ↦ X i.val k * Y k j.val)

theorem splitFibre_submatrix_mul (w : I → ℝ) (a : ℝ) (X Y : Matrix I I S)
    (hX : ∀ i j, w i ≠ w j → X i j = 0) :
    (X * Y).submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) =
      X.submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) *
        Y.submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) :=
  splitFibre_submatrix_mul_of_row_support w a X Y
    (fun i hi j hj ↦ hX i j (fun h ↦ hj (h.symm.trans hi)))

end MatrixRestriction

section OriginalSplitFibre

variable {n : ℕ} (d : Fin n → ℝ)

local notation "L" => lemma47OriginalSplitLeviLie n d
local notation "e" => symplecticComplexification (I := Fin n)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) d

/-- The index set of the split eigenspace of value `a`. -/
abbrev lemma47SplitFibre (a : ℝ) := {i : Fin n ⊕ Fin n // (w i) = a}

local notation "Mat" a => Matrix (lemma47SplitFibre d a) (lemma47SplitFibre d a) ℂ

private theorem originalLevi_split_support (X : L) :
    ∀ i j, w i ≠ w j → ((e) X.val).val i j = 0 :=
  (mem_lemma47SplitLeviMatrixLie d ((e) X.val)).mp X.property

/-- Restriction of the Levi Lie algebra to a single eigenspace of the
split element, in the defining symplectic representation. -/
def lemma47SplitFibreLieHom (a : ℝ) : L →ₗ⁅ℂ⁆ Mat a where
  toFun X := ((e) X.val).val.submatrix Subtype.val Subtype.val
  map_add' X Y := by
    have h := (e).map_add X.val Y.val
    apply Matrix.ext
    intro i j
    exact congrArg (fun M : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ M.val i.val j.val) h
  map_smul' z X := by
    have h := (e).map_smul z X.val
    apply Matrix.ext
    intro i j
    exact congrArg (fun M : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ M.val i.val j.val) h
  map_lie' {X Y} := by
    let A := ((e) X.val).val
    let B := ((e) Y.val).val
    change ((e) ⁅X.val, Y.val⁆).val.submatrix Subtype.val Subtype.val =
      A.submatrix Subtype.val Subtype.val * B.submatrix Subtype.val Subtype.val -
      B.submatrix Subtype.val Subtype.val * A.submatrix Subtype.val Subtype.val
    rw [LieEquiv.map_lie]
    change (A * B - B * A).submatrix Subtype.val Subtype.val = _
    change (A * B).submatrix Subtype.val Subtype.val -
      (B * A).submatrix Subtype.val Subtype.val = _
    exact congrArg₂ (· - ·) (splitFibre_submatrix_mul _ a A B (originalLevi_split_support d X))
      (splitFibre_submatrix_mul _ a B A (originalLevi_split_support d Y))

/-- The logarithmic determinant differential on a split general
linear factor. -/
def lemma47SplitFibreTrace (a : ℝ) : L →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap (α := ℂ) (n := lemma47SplitFibre d a) (R := ℂ)).comp
    (lemma47SplitFibreLieHom d a).toLinearMap

theorem lemma47SplitFibreTrace_lie (a : ℝ) (x y : L) :
    lemma47SplitFibreTrace d a ⁅x, y⁆ = 0 := by
  change Matrix.trace ((lemma47SplitFibreLieHom d a) ⁅x, y⁆) = 0
  rw [LieHom.map_lie]
  change Matrix.trace ((lemma47SplitFibreLieHom d a x) * (lemma47SplitFibreLieHom d a y) -
    (lemma47SplitFibreLieHom d a y) * (lemma47SplitFibreLieHom d a x)) = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

end OriginalSplitFibre

end ClassicalFPP.SectionFour
