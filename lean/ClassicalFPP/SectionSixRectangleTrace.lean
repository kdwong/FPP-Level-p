import ClassicalFPP.SectionSixNoncompactRectangle
import Mathlib.LinearAlgebra.Trace

/-! The Cartan trace on the noncompact orthogonal nilradical. -/

noncomputable section
open Matrix Module
open scoped Classical BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

instance noncompactPositiveRectangleFintype (aL : L → ℝ) (aR : R → ℝ) :
    Fintype (NoncompactPositiveRectangle aL aR) :=
  inferInstanceAs (Fintype {ij : L × R // aR ij.2 < aL ij.1})

def rectangleDiagonalAction (aL : L → ℝ) (aR : R → ℝ) (dL : L → ℂ) (dR : R → ℂ) :
    Module.End ℂ (NoncompactPositiveRectangle aL aR → ℂ) where
  toFun f p := (dL p.val.1 - dR p.val.2) * f p
  map_add' f g := by
    funext p
    change (dL p.val.1 - dR p.val.2) * (f p + g p) =
      (dL p.val.1 - dR p.val.2) * f p + (dL p.val.1 - dR p.val.2) * g p
    ring
  map_smul' z f := by
    funext p
    change (dL p.val.1 - dR p.val.2) * (z * f p) = z * ((dL p.val.1 - dR p.val.2) * f p)
    ring

theorem rectangleDiagonalAction_trace (aL : L → ℝ) (aR : R → ℝ) (dL : L → ℂ) (dR : R → ℂ) :
    LinearMap.trace ℂ (NoncompactPositiveRectangle aL aR → ℂ) (rectangleDiagonalAction aL aR dL dR) =
      ∑ p : NoncompactPositiveRectangle aL aR, (dL p.val.1 - dR p.val.2) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (NoncompactPositiveRectangle aL aR))]
  apply Finset.sum_congr rfl
  intro p _
  simp [LinearMap.toMatrix_apply, rectangleDiagonalAction]

theorem positiveRectangle_intertwines_cartan
    (oppL : L → L) (hL : Function.Involutive oppL) (oppR : R → R) (hR : Function.Involutive oppR)
    (aL : L → ℝ) (haL : ∀ i, aL (oppL i) = -aL i)
    (aR : R → ℝ) (haR : ∀ j, aR (oppR j) = -aR j)
    (dL : L → ℂ) (hdL : ∀ i, dL (oppL i) = -dL i)
    (dR : R → ℂ) (hdR : ∀ j, dR (oppR j) = -dR j) :
    (positiveNoncompactRectangleEquiv oppL hL oppR hR aL haL aR haR).toLinearMap.comp
      (nilradicalCartanAction (Sum.map oppL oppR) (Sum.elim aL aR)
        (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) (Sum.elim dL dR)
        (by rintro (i | j); exact hdL i; exact hdR j)) =
      (rectangleDiagonalAction aL aR dL dR).comp
        (positiveNoncompactRectangleEquiv oppL hL oppR hR aL haL aR haR).toLinearMap := by
  apply LinearMap.ext
  intro M
  funext p
  rfl

theorem noncompact_nilradical_trace_rectangle
    (oppL : L → L) (hL : Function.Involutive oppL) (oppR : R → R) (hR : Function.Involutive oppR)
    (aL : L → ℝ) (haL : ∀ i, aL (oppL i) = -aL i)
    (aR : R → ℝ) (haR : ∀ j, aR (oppR j) = -aR j)
    (dL : L → ℂ) (hdL : ∀ i, dL (oppL i) = -dL i)
    (dR : R → ℂ) (hdR : ∀ j, dR (oppR j) = -dR j) :
    LinearMap.trace ℂ
      (positiveNoncompactMatrices (Sum.map oppL oppR) (Sum.elim aL aR)
        (Sum.elim (fun _ ↦ true) (fun _ ↦ false)))
      (nilradicalCartanAction (Sum.map oppL oppR) (Sum.elim aL aR)
        (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) (Sum.elim dL dR)
        (by rintro (i | j); exact hdL i; exact hdR j)) =
      ∑ p : NoncompactPositiveRectangle aL aR, (dL p.val.1 - dR p.val.2) := by
  let E := positiveNoncompactRectangleEquiv oppL hL oppR hR aL haL aR haR
  let A := nilradicalCartanAction (Sum.map oppL oppR) (Sum.elim aL aR)
    (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) (Sum.elim dL dR)
    (by rintro (i | j); exact hdL i; exact hdR j)
  have hconj : E.conj A = rectangleDiagonalAction aL aR dL dR := by
    apply LinearMap.ext
    intro f
    have h := LinearMap.congr_fun
      (positiveRectangle_intertwines_cartan oppL hL oppR hR aL haL aR haR dL hdL dR hdR) (E.symm f)
    change E (A (E.symm f)) = rectangleDiagonalAction aL aR dL dR f
    change E (A (E.symm f)) = rectangleDiagonalAction aL aR dL dR (E (E.symm f)) at h
    simpa only [LinearEquiv.apply_symm_apply] using h
  have ht := LinearMap.trace_conj' A E
  rw [hconj, rectangleDiagonalAction_trace] at ht
  exact ht.symm

theorem rectangle_weight_sum_eq_ite (aL : L → ℝ) (aR : R → ℝ) (dL : L → ℂ) (dR : R → ℂ) :
    (∑ p : NoncompactPositiveRectangle aL aR, (dL p.val.1 - dR p.val.2)) =
      ∑ i : L, ∑ j : R, if aR j < aL i then dL i - dR j else 0 := by
  change (∑ p : {ij : L × R // aR ij.2 < aL ij.1}, (dL p.val.1 - dR p.val.2)) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun ij : L × R ↦ aR ij.2 < aL ij.1))
    (fun ij ↦ by simp) (fun ij ↦ dL ij.1 - dR ij.2)]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]

end ClassicalFPP.SectionSix
