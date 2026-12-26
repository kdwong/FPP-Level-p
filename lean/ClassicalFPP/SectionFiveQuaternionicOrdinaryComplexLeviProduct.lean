import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLie
import ClassicalFPP.SymplecticMatrixFrame
import ClassicalFPP.SymplecticReindex

/-! The original complex split centralizer, by the Section 4 Levi product theorem. -/

noncomputable section
open Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "O" => Fin (s + m) ⊕ Fin s
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "T" => Fin m ⊕ (Σ _ : Fin s, Fin 1 ⊕ Fin 1)
local notation "F" => quaternionicOrdinaryCanonicalEigenCoordinates s m
local notation "e" => quaternionicOrdinaryCanonicalPositiveIndices s m

/-- The prescribed symplectic frame, with the positive axes labelled
exactly as in the general split-Levi theorem of Section 4. -/
def quaternionicOrdinaryComplexGroupCoordinates :
    Matrix.symplecticGroup O ℂ ≃* Matrix.symplecticGroup T ℂ :=
  (symplecticMatrixFrameEquiv (F)
    (quaternionicOrdinaryCanonicalEigenCoordinates_form s m)).trans
      (symplecticReindex (e).symm)

/-- The same coordinate change on the complete defining matrix algebra. -/
def quaternionicOrdinaryComplexMatrixCoordinates :
    Matrix (O ⊕ O) (O ⊕ O) ℂ ≃ₐ[ℂ] Matrix (T ⊕ T) (T ⊕ T) ℂ :=
  (matrixFrameAlgEquiv (F)).trans (symplecticCoordinateReindex (e).symm)

local notation "Q" => quaternionicOrdinaryComplexGroupCoordinates s m
local notation "R" => quaternionicOrdinaryComplexMatrixCoordinates s m
local notation "I" => fun _ : Fin s ↦ Fin 1 ⊕ Fin 1

/-- The original split element has exactly the diagonal used in Section 4,
including its residual zero block and both signs of every line weight. -/
theorem quaternionicOrdinaryComplexMatrixCoordinates_split (d : Fin s → ℝ) :
    (R) (quaternionicResidualSplitElement s m d).val.val =
      Matrix.diagonal (fun i ↦
        algebraMap ℝ ℂ (SectionFour.lemma47LeviSplitWeights (Z := Fin m) I d i)) := by
  have h : matrixFrameAlgEquiv (F) (quaternionicResidualSplitElement s m d).val.val =
      Matrix.diagonal (fun i ↦ (quaternionicOrdinaryCanonicalSplitEigenvalues s m d i : ℂ)) :=
    quaternionicOrdinaryCanonicalLieEquiv_split s m d
  change symplecticCoordinateReindex (e).symm
    (matrixFrameAlgEquiv (F) (quaternionicResidualSplitElement s m d).val.val) = _
  rw [h]
  ext i j
  simp only [symplecticCoordinateReindex, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sumCongr_symm, Equiv.symm_symm]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq,
      quaternionicOrdinaryCanonicalPositiveIndices_weights]
    rfl
  · rw [Matrix.diagonal_apply_ne _ (fun heq ↦ hij
      ((Equiv.sumCongr (e) (e)).injective heq)), Matrix.diagonal_apply_ne _ hij]

/-- The complex Levi in the original defining coordinates. The following
membership theorem identifies it with the full original split centralizer. -/
def quaternionicOrdinaryComplexLeviGroup (d : Fin s → ℝ) :
    Subgroup (Matrix.symplecticGroup O ℂ) :=
  (SectionFour.lemma47SplitLevi (Z := Fin m) (S := ℂ) I d).comap (Q).toMonoidHom

theorem quaternionicOrdinaryComplexLeviGroup_mem_iff (d : Fin s → ℝ)
    (g : Matrix.symplecticGroup O ℂ) :
    g ∈ quaternionicOrdinaryComplexLeviGroup s m d ↔
      Commute g.val (quaternionicResidualSplitElement s m d).val.val := by
  change Commute ((R) g.val) (Matrix.diagonal (fun i ↦
    algebraMap ℝ ℂ (SectionFour.lemma47LeviSplitWeights (Z := Fin m) I d i))) ↔ _
  rw [← quaternionicOrdinaryComplexMatrixCoordinates_split]
  change (R) g.val * (R) _ = (R) _ * (R) g.val ↔ _
  rw [← map_mul, ← map_mul, (R).injective.eq_iff]
  rfl

private def complexLeviCoordinates (d : Fin s → ℝ) :
    quaternionicOrdinaryComplexLeviGroup s m d ≃*
      SectionFour.lemma47SplitLevi (Z := Fin m) (S := ℂ) I d where
  toFun g := ⟨(Q) g.val, g.property⟩
  invFun g := ⟨(Q).symm g.val, by
    change (Q) ((Q).symm g.val) ∈
      SectionFour.lemma47SplitLevi (Z := Fin m) (S := ℂ) I d
    rw [(Q).apply_symm_apply]
    exact g.property⟩
  left_inv g := Subtype.ext ((Q).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((Q).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext ((Q).map_mul g.val h.val)

/-- The full original complex split centralizer is the product of its
residual symplectic group and one two-dimensional general linear group per
quaternionic line. This is the Section 4 theorem in the prescribed frame. -/
def quaternionicOrdinaryComplexLeviProductEquiv (d : Fin s → ℝ)
    (hd : ∀ i, 0 < d i) (hinj : Function.Injective d) :
    (Matrix.symplecticGroup (Fin m) ℂ ×
      (∀ _ : Fin s, Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℂ)) ≃*
        quaternionicOrdinaryComplexLeviGroup s m d :=
  (SectionFour.lemma47SplitLeviEquiv I d hd hinj).trans
    (complexLeviCoordinates s m d).symm

end ClassicalFPP.SectionFive
