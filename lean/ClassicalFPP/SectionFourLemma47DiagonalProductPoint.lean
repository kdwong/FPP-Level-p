import ClassicalFPP.SectionFourLemma47DiagonalConjugation
import ClassicalFPP.SectionFourLemma47CompactProductPoint
import ClassicalFPP.SectionFourLemma47IsotropicCompactBlocks
import ClassicalFPP.SectionFourLemma47BlockRestriction
import ClassicalFPP.SectionFourLemma47ProductAxes
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints

/-! The simultaneous compact torus of the inducing factors in its ambient diagonal frame. -/

noncomputable section

open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "X₀" => Fin m ⊕ Sigma I₀

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp

/-- The diagonal values on every nonzero split block in its isotropic
or one-dimensional frame. -/
def lemma47DiagonalPositiveValues (x : Fin R → ℂˣ) (s : Fin j ⊕ Fin b → ℂˣ) :
    (i : J₀) → I₀ i → ℂˣ
  | .inl i => fun u ↦ if u = 0 then x i else (x i)⁻¹
  | .inr i => fun _ ↦ s i

/-- The combined diagonal of the point, before reindexing to the ambient
compact group. -/
def lemma47DiagonalProductValues (z : Fin m → ℂˣ) (x : Fin R → ℂˣ)
    (s : Fin j ⊕ Fin b → ℂˣ) : X₀ → ℂˣ :=
  Sum.elim z (fun u ↦ lemma47DiagonalPositiveValues x s u.1 u.2)

private theorem diagonal_sum_sigma {A D : Type} [DecidableEq A] [DecidableEq D]
    {I : D → Type} [∀ i, DecidableEq (I i)] (a : A → ℂ) (d : ∀ i, I i → ℂ) :
    Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.blockDiagonal' fun i ↦ Matrix.diagonal (d i)) =
      Matrix.diagonal (Sum.elim a fun u : Sigma I ↦ d u.1 u.2) := by
  ext (u | ⟨u, x⟩) (v | ⟨v, y⟩)
  · simp [Matrix.fromBlocks, Matrix.diagonal_apply]
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks]
  · by_cases h : u = v
    · subst v
      simp [Matrix.fromBlocks, Matrix.diagonal_apply]
    · simp [Matrix.fromBlocks, h]

private theorem planeOrthogonalDiagonalMatrix_diagonal (z : ℂˣ) :
    planeOrthogonalDiagonalMatrix z = Matrix.diagonal fun u : Fin 2 ↦
      ((if u = 0 then z else z⁻¹ : ℂˣ) : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeOrthogonalDiagonalMatrix]

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "ρ" => lemma47SplitCompactComplexRestriction w
local notation "point" => (lemma47SplitCompactNativePoint (n := n) (Z := Fin m) (J := J₀) I₀ e d)
local notation "frame" => (lemma47CompactIsotropicFrame (n := n) (m := m) (R := R) (j := j) (b := b) e)

/-- The point specified by independent residual diagonal values, plane
torus values, and signs. -/
def lemma47SplitDiagonalProductPoint
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
    (z : Fin m → ℂˣ) (x : Fin R → ℂˣ) (s : Fin j ⊕ Fin b → ℂˣ) (hs : ∀ i, (s i : ℂ) ^ 2 = 1) :
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) →ₐ[ℂ] ℂ :=
  lemma47SplitCompactProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he (lemma47NativeDiagonalPoint m z)
    (fun i ↦ planeOrthogonalDiagonalPoint (x i)) (fun i ↦ (s i : ℂ)) hs

private theorem diagonalProduct_frame_component (z : Fin m → ℂˣ) (x : Fin R → ℂˣ)
    (s : Fin j ⊕ Fin b → ℂˣ) (hs : ∀ i, (s i : ℂ) ^ 2 = 1) (i : J₀) :
    let a := lemma47CompactProductPointData (lemma47NativeDiagonalPoint m z)
      (fun i ↦ planeOrthogonalDiagonalPoint (x i)) (fun i ↦ (s i : ℂ)) hs
    lemma47CompactFrameBlockInverse i * (a.val.2 i).val * lemma47CompactFrameBlock i =
      Matrix.diagonal fun u ↦ (lemma47DiagonalPositiveValues x s i u : ℂ) := by
  dsimp only
  cases i with
  | inl i =>
    rw [lemma47CompactProductPointData_plane, lemma47CompactFrameBlockInverse, lemma47CompactFrameBlock,
      planeOrthogonalDiagonalPoint_matrix]
    simp only [← Matrix.mul_assoc, planeIsotropicChange_inverse_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, planeIsotropicChange_inverse_mul, Matrix.mul_one]
    exact planeOrthogonalDiagonalMatrix_diagonal (x i)
  | inr i =>
    rw [lemma47CompactProductPointData_line, lemma47CompactFrameBlockInverse, lemma47CompactFrameBlock,
      Matrix.one_mul, Matrix.mul_one]
    rfl

include e d hd he in
/-- Conjugation by the blockwise isotropic frame makes the simultaneous
compact point diagonal, with the specified values on the ambient axes. -/
theorem lemma47SplitDiagonalProductPoint_matrix (z : Fin m → ℂˣ) (x : Fin R → ℂˣ)
    (s : Fin j ⊕ Fin b → ℂˣ) (hs : ∀ i, (s i : ℂ) ^ 2 = 1) :
    let p := lemma47SplitDiagonalProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he z x s hs
    let g := frame
    (g⁻¹).val * (point (toConv p)).val * g.val =
      Matrix.diagonal fun i ↦ (lemma47DiagonalProductValues z x s (e.symm i) : ℂ) := by
  let q := lemma47NativeDiagonalPoint m z
  let l (i : Fin R) := planeOrthogonalDiagonalPoint (x i)
  let p := lemma47SplitDiagonalProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he z x s hs
  let a := lemma47CompactProductPointData q l (fun i ↦ (s i : ℂ)) hs
  let g := frame
  have hAp : lemma47SplitCompactBlockPointsEquiv (n := n) (T := ℂ) (Z := Fin m) (J := J₀) I₀ e d hd he p = a :=
    lemma47SplitCompactProductPoint_data (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he q l _ hs
  have hq := (lemma47NativeCompactHopfEquiv_atPoint m (toConv q)).symm.trans
    (lemma47NativeDiagonalPoint_matrix m z)
  have hres : a.val.1.val.toBlocks₁₁ + Complex.I • a.val.1.val.toBlocks₁₂ =
      Matrix.diagonal fun i ↦ (z i : ℂ) := by
    rw [lemma47CompactProductPointData_residual q l _ hs]
    exact (lemma47NativeCompactPhase_matrix (toConv q)).symm.trans hq
  have hB := lemma47SplitCompact_nativePhaseMatrix I₀ e d hd he p
  dsimp only at hB
  rw [hAp, hres] at hB
  have hc := lemma47CompactIsotropicFrame_on_blockMatrix (n := n) (m := m) (R := R) (j := j) (b := b) e
    (point (toConv p)).val _ _ hB
  have hb := funext (diagonalProduct_frame_component z x s hs)
  change (((g⁻¹).val * (point (toConv p)).val * g.val).submatrix e e) = _ at hc
  rw [hb, diagonal_sum_sigma] at hc
  apply (Matrix.reindexAlgEquiv ℂ ℂ e).symm.injective
  refine hc.trans ?_
  ext u v
  have hfun : Sum.elim (fun i ↦ (z i : ℂ))
      (fun u : Sigma I₀ ↦ (lemma47DiagonalPositiveValues x s u.1 u.2 : ℂ)) =
      (fun u : X₀ ↦ (lemma47DiagonalProductValues z x s u : ℂ)) := by
    funext i
    cases i <;> rfl
  rw [hfun]
  change _ = Matrix.diagonal (fun i ↦ (lemma47DiagonalProductValues z x s (e.symm i) : ℂ)) (e u) (e v)
  simp [Matrix.diagonal_apply, e.injective.eq_iff]

/-- The character of a diagonal weight evaluates as the product of the
residual monomials, plane differences, and line monomials. -/
theorem lemma47DiagonalProduct_character (β : Fin n → ℤ) (z : Fin m → ℂˣ) (x : Fin R → ℂˣ)
    (s : Fin j ⊕ Fin b → ℂˣ) :
    let rowWeight := lemma47ProductWeight e β
    (∏ i, (((lemma47DiagonalProductValues z x s (e.symm i)) ^ β i : ℂˣ) : ℂ)) =
      (∏ i, (((z i) ^ rowWeight.holomorphic i : ℂˣ) : ℂ)) *
        ((∏ i, (((x i) ^ (rowWeight.upper i - rowWeight.lower i) : ℂˣ) : ℂ)) *
          ((∏ i, (((s (.inl i)) ^ rowWeight.signLine i : ℂˣ) : ℂ)) *
            ∏ i, (((s (.inr i)) ^ rowWeight.trivialLine i : ℂˣ) : ℂ))) := by
  let rowWeight := lemma47ProductWeight e β
  have hr := e.prod_comp (fun i : Fin n ↦ (((lemma47DiagonalProductValues z x s (e.symm i)) ^ β i : ℂˣ) : ℂ))
  rw [← hr]
  simp only [e.symm_apply_apply, Fintype.prod_sum_type, lemma47DiagonalProductValues, Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.prod_sigma, Fintype.prod_sum_type]
  congr 1
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.prod_univ_two, lemma47DiagonalPositiveValues, ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    rw [← Units.val_mul, _root_.inv_zpow, ← _root_.zpow_sub]
    rfl
  · rw [Fintype.prod_sum_type]
    congr 1 <;> apply Finset.prod_congr rfl <;> intro i _ <;> rw [Fin.prod_univ_one] <;> rfl

end ClassicalFPP.SectionFour
